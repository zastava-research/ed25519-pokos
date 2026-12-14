//! Exact zero-remainder checks for fixed affine chord windows.
//! Hints choose canonical coordinates. The constraints accept bounded residue representatives.
use binius_circuits::bignum::{
    BigUint as Nat, add, assert_eq, num_biguint_from_u64_limbs, sub, textbook_mul, textbook_square,
};
use binius_core::Word;
use binius_frontend::{CircuitBuilder as Builder, Hint, Wire};
use num_bigint::BigUint;

use crate::field::{Field, constant, prime};

fn value(words: &[Word]) -> BigUint {
    num_biguint_from_u64_limbs(words.iter().map(|w| w.as_u64()))
}

fn write(value: &BigUint, out: &mut [Word]) {
    out.fill(Word::ZERO);
    let limbs = value.to_u64_digits();
    assert!(limbs.len() <= out.len());
    for (wire, word) in out.iter_mut().zip(limbs) {
        *wire = Word(word);
    }
}

fn native_fold(v: BigUint) -> BigUint {
    let high = &v >> 256usize;
    v - (&high << 256usize) + high * 38u8
}

fn bias(p: &BigUint) -> BigUint {
    // -A*beta is a positive, two-coefficient integer well below p.
    p * 5u8 + 486662u64 * 486664
}

struct WindowHint;
impl Hint for WindowHint {
    const NAME: &'static str = "zastava.pokos.zero_chord.v1";
    fn shape(&self, _: &[usize]) -> (usize, usize) {
        (16, 15)
    }
    fn execute(&self, _: &[usize], inputs: &[Word], out: &mut [Word]) {
        let p = prime();
        let x = value(&inputs[..4]);
        let y = value(&inputs[4..8]);
        let qh = value(&inputs[8..12]);
        let ny = value(&inputs[12..]);
        let delta = &qh - &x;
        let inverse = delta.modinv(&p).expect("distinct fixed-window abscissae");
        let slope = ((&p - (&y + &ny) % &p) * inverse) % &p;
        let square = &slope * &slope;
        let xn = (&square + bias(&p) - &x - &qh) % &p;
        let delta_next = &xn + &p - &x;
        let yn = (&p - (&slope * &delta_next + &y) % &p) % &p;
        let numerators = [
            native_fold(&slope * delta) + &y + ny,
            native_fold(square) + bias(&p) - &x - &xn - qh,
            native_fold(&slope * delta_next) + &y + &yn,
        ];
        for (i, coordinate) in [&slope, &xn, &yn].into_iter().enumerate() {
            write(coordinate, &mut out[4 * i..4 * i + 4]);
        }
        for (i, n) in numerators.into_iter().enumerate() {
            write(&(n / &p), &mut out[12 + i..13 + i]);
        }
    }
}

struct EndpointHint;
impl Hint for EndpointHint {
    const NAME: &'static str = "zastava.pokos.zero_endpoint.v1";
    fn shape(&self, _: &[usize]) -> (usize, usize) {
        (12, 6)
    }
    fn execute(&self, params: &[usize], inputs: &[Word], out: &mut [Word]) {
        let p = prime();
        let x = value(&inputs[..4]);
        let y = value(&inputs[4..8]);
        let pub_y = value(&inputs[8..]);
        let free = params == [1];
        let c = 486664u32;
        let unsigned_x = (&x * c * y.modinv(&p).expect("non-torsion endpoint")) % &p;
        let (xa, y_factor, x_factor) = if free {
            ((&p - unsigned_x) % &p, &p + c - &x, x.clone())
        } else {
            (unsigned_x, &p - c + &x, 2u8 * &p - &x)
        };
        let e1 = (native_fold(pub_y * y_factor) + &x + c) / &p;
        let e2 = (native_fold(&xa * y) + c * x_factor) / &p;
        write(&xa, &mut out[..4]);
        write(&e1, &mut out[4..5]);
        write(&e2, &mut out[5..]);
    }
}

fn nat(words: &[Wire]) -> Nat {
    Nat {
        limbs: words.to_vec(),
    }
}

/// Exact column-wise multi-operand addition, with all outgoing carries constrained.
fn sum(b: &Builder, terms: &[&Nat]) -> Nat {
    let zero = b.add_constant_64(0);
    let mut result = Vec::with_capacity(5);
    let mut carries = Vec::new();
    for column in 0..5 {
        let mut words: Vec<_> = terms
            .iter()
            .filter_map(|t| t.limbs.get(column).copied())
            .collect();
        words.resize(words.len().max(carries.len() + 1), zero);
        let mut next = Vec::new();
        let mut value = words.pop().unwrap();
        while let Some(word) = words.pop() {
            let (low, carry) = b.iadd_cin_cout(value, word, carries.pop().unwrap_or(zero));
            value = low;
            next.push(carry);
        }
        assert!(carries.is_empty());
        result.push(value);
        carries = next;
    }
    for carry in carries {
        b.assert_false("zero-remainder top carry", carry);
    }
    Nat { limbs: result }
}

/// Check fold(product) + left = right + e*p over the integers.
/// A 64-bit quotient suffices. The exact product 19*e must fit in one word.
/// e*2^255 fits in five limbs even at the largest admitted e.
fn check(b: &Builder, product: Nat, left: &[&Nat], right: &[&Nat], e: Wire) {
    let (lo, hi) = product.split_at_limbs(4);
    let times38 = textbook_mul(b, &hi, &nat(&[b.add_constant_64(38)]));
    let (overflow, correction) = b.imul(e, b.add_constant_64(19));
    b.assert_zero("small folded quotient", overflow);
    let correction = nat(&[correction]);
    let zero = b.add_constant_64(0);
    let shifted = nat(&[zero, zero, zero, b.shl(e, 63), b.shr(e, 1)]);
    let mut lhs = vec![&lo, &times38];
    lhs.extend_from_slice(left);
    lhs.push(&correction);
    let lhs = sum(b, &lhs);
    let rhs = if right.is_empty() {
        shifted
    } else {
        let mut terms = right.to_vec();
        terms.push(&shifted);
        sum(b, &terms)
    };
    assert_eq(b, "exact folded chord relation", &lhs, &rhs);
}

pub fn high_x(x: &BigUint, p: &BigUint) -> BigUint {
    let lifted = x + p;
    if lifted.bit(255) { lifted } else { lifted + p }
}

/// X < 2^255; Qh is a selected high representative; ny = -Y(Q) mod p.
/// The coset or clamped-prefix invariant and authentic table rows imply Qh != X mod p.
pub fn chord(f: &Field, x: &Nat, y: &Nat, qh: &Nat, ny: &Nat, positive_bias: &Nat) -> (Nat, Nat) {
    let b = f.b;
    let inputs = [&x.limbs[..], &y.limbs, &qh.limbs, &ny.limbs].concat();
    let advice = b.call_hint(WindowHint, &[], &inputs);
    let slope = nat(&advice[..4]);
    let xn = nat(&advice[4..8]);
    let yn = nat(&advice[8..12]);
    b.assert_false("low representative of next X", xn.limbs[3]);
    let d1 = sub(b, qh, x);
    check(b, textbook_mul(b, &slope, &d1), &[y, ny], &[], advice[12]);
    check(
        b,
        textbook_square(b, &slope),
        &[positive_bias],
        &[x, &xn, qh],
        advice[13],
    );
    let d2 = sub(b, &add(b, &xn, &f.p), x);
    check(b, textbook_mul(b, &slope, &d2), &[y, &yn], &[], advice[14]);
    (xn, yn)
}

pub fn positive_bias(b: &Builder, p: &BigUint) -> Nat {
    Nat::new_constant(b, &bias(p)).zero_extend(b, 5)
}

pub fn endpoint(f: &Field, x: &Nat, y: &Nat, pubkey: &Nat, free: bool) {
    let b = f.b;
    let p = prime();
    let mut public_y = pubkey.clone();
    public_y.limbs[3] = b.band(public_y.limbs[3], b.add_constant_64(u64::MAX >> 1));
    f.bound(&public_y);
    let inputs = [&x.limbs[..], &y.limbs, &public_y.limbs].concat();
    let params: &[usize] = if free { &[1] } else { &[] };
    let out = b.call_hint(EndpointHint, params, &inputs);
    let xa = nat(&out[..4]);
    f.bound(&xa);
    let coefficient = nat(&[b.add_constant_64(486664)]);
    // With beta = -486664 the direct Edwards point has
    // y_ed = (X-beta)/(X+beta), x_ed = beta*X/Y. Translation by T negates both.
    let bx = if free {
        sub(b, &constant(b, &(&p + 486664u32)), x)
    } else {
        add(b, &constant(b, &(&p - 486664u32)), x)
    };
    check(
        b,
        textbook_mul(b, &public_y, &bx),
        &[x, &coefficient],
        &[],
        out[4],
    );
    let x_factor = if free {
        x.clone()
    } else {
        sub(b, &constant(b, &(p * 2u8)), x)
    };
    let scaled = textbook_mul(b, &x_factor, &coefficient);
    check(b, textbook_mul(b, &xa, y), &[&scaled], &[], out[5]);
    b.assert_eq(
        "canonical x parity",
        b.shl(xa.limbs[0], 63),
        b.band(pubkey.limbs[3], b.add_constant_64(1u64 << 63)),
    );
}
