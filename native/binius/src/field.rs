//! Exact integer identities over four little-endian 64-bit limbs.
use binius_circuits::bignum::{
    BigUint as Nat, BigUintDivideHint, ModDivideHint, ModReduce, PseudoMersenneModReduce,
    PseudoMersennePrimeField, add, assert_eq, biguint_lt, select, textbook_mul, textbook_square,
};
use binius_frontend::{CircuitBuilder as Builder, Wire};
use num_bigint::BigUint;

#[derive(Debug, Copy, Clone, PartialEq)]
// The released driver selects the relation and zero-remainder variants.
#[allow(dead_code)]
pub enum Reduction {
    Generic,
    DoubleP,
    Fold255,
    Hint,
    Carry,
    Relation,
    Zero,
}

pub fn prime() -> BigUint {
    (BigUint::from(1u8) << 255usize) - 19u8
}

pub fn constant(b: &Builder, n: &BigUint) -> Nat {
    Nat::new_constant(b, n).zero_extend(b, 4)
}

fn small(b: &Builder, n: u64) -> Nat {
    Nat {
        limbs: vec![b.add_constant_64(n)],
    }
}

fn canonical(b: &Builder, n: &Nat, modulus: &Nat) {
    b.assert_true("canonical", biguint_lt(b, n, modulus));
}

/// Precondition: x < 2p. The borrow's MSB selects the original input on underflow.
fn reduce_once(b: &Builder, x: &Nat, p: &Nat) -> Nat {
    let mut borrow = b.add_constant_64(0);
    let limbs = x
        .limbs
        .iter()
        .zip(&p.limbs)
        .map(|(&a, &m)| {
            let (d, next) = b.isub_bin_bout(a, m, borrow);
            borrow = next;
            d
        })
        .collect();
    select(b, borrow, x, &Nat { limbs })
}

fn low255(b: &Builder, x: &Nat) -> Nat {
    let mut limbs = x.limbs[..4].to_vec();
    limbs[3] = b.band(limbs[3], b.add_constant_64(u64::MAX >> 1));
    Nat { limbs }
}

fn fold255(b: &Builder, x: &Nat, p: &Nat) -> Nat {
    // Canonical inputs imply x < p^2 < 2^510. Explicitly cover the truncated bit.
    b.assert_false("high fits four words", x.limbs[7]);
    let high = Nat {
        limbs: (3..7)
            .map(|i| b.bxor(b.shr(x.limbs[i], 63), b.shl(x.limbs[i + 1], 1)))
            .collect(),
    };
    let t = add(
        b,
        &low255(b, x).zero_extend(b, 5),
        &textbook_mul(b, &high, &small(b, 19)),
    );
    // t < 20 * 2^255, so its entire quotient by 2^255 fits in five bits.
    let e = b.bxor(b.shl(t.limbs[4], 1), b.shr(t.limbs[3], 63));
    let (hi, lo) = b.imul(e, b.add_constant_64(19));
    b.assert_eq("single-word correction", hi, b.add_constant_64(0));
    let corrected = add(
        b,
        &low255(b, &t),
        &Nat { limbs: vec![lo] }.zero_extend(b, 4),
    );
    reduce_once(b, &corrected, p)
}

fn folded_hint(b: &Builder, x: &Nat, p: &Nat, expected: Option<&Nat>) -> Nat {
    let (low, high) = x.clone().split_at_limbs(4);
    let t = add(
        b,
        &low.zero_extend(b, 5),
        &textbook_mul(b, &high, &small(b, 38)),
    );
    let (quotient, limbs) = BigUintDivideHint::call(b, &t.limbs, &p.limbs);
    // Only the low word is a witness to the identity. Higher hint outputs are unused.
    let e = quotient[0];
    let r = if let Some(value) = expected {
        // The caller already proved canonicality of this supplied field element.
        value.clone()
    } else {
        let r = Nat { limbs };
        canonical(b, &r, p);
        r
    };
    b.assert_true(
        "small folded quotient",
        b.icmp_ule(e, b.add_constant_64(21)),
    );
    let (_, correction) = b.imul(e, b.add_constant_64(19)); // 19*21 fits in a word
    let lhs = add(
        b,
        &t,
        &Nat {
            limbs: vec![correction],
        }
        .zero_extend(b, 5),
    );
    let mut rhs = r.limbs.clone();
    rhs[3] = b.bxor(rhs[3], b.shl(e, 63)); // r < p, so these bits are disjoint
    rhs.push(b.shr(e, 1));
    assert_eq(b, "L+38H+19e = r+2^255 e", &lhs, &Nat { limbs: rhs });
    r
}

pub struct Field<'a> {
    pub b: &'a Builder,
    pub p: Nat,
    arithmetic: PseudoMersennePrimeField,
    mode: Reduction,
}

impl<'a> Field<'a> {
    pub fn new(b: &'a Builder, mode: Reduction) -> Self {
        Self {
            b,
            p: constant(b, &prime()),
            arithmetic: PseudoMersennePrimeField::new(b, 255, &[19]),
            mode,
        }
    }
    pub fn bound(&self, x: &Nat) {
        canonical(self.b, x, &self.p);
    }
    pub fn add(&self, x: &Nat, y: &Nat) -> Nat {
        if matches!(self.mode, Reduction::Carry | Reduction::Relation) {
            return reduce_once(self.b, &add(self.b, x, y), &self.p);
        }
        self.arithmetic.add(self.b, x, y)
    }
    pub fn sub(&self, x: &Nat, y: &Nat) -> Nat {
        if !matches!(self.mode, Reduction::Carry | Reduction::Relation) {
            return self.arithmetic.sub(self.b, x, y);
        }
        // a-b mod 2^256, followed by a masked +p if a<b. Dropping the
        // final carry is exact because a-b+p is then in [1,p).
        let b = self.b;
        let zero = b.add_constant_64(0);
        let mut borrow = zero;
        let mut diff = Vec::with_capacity(4);
        for (&a, &c) in x.limbs.iter().zip(&y.limbs) {
            let (lo, next) = b.isub_bin_bout(a, c, borrow);
            diff.push(lo);
            borrow = next;
        }
        let mask = b.sar(borrow, 63);
        let mut carry = zero;
        for (lo, &limb) in diff.iter_mut().zip(&self.p.limbs) {
            let (sum, next) = b.iadd_cin_cout(*lo, b.band(mask, limb), carry);
            *lo = sum;
            carry = next;
        }
        Nat { limbs: diff }
    }

    /// Requires canonical operands. Each path returns a canonical residue.
    pub fn mul(&self, a: &Nat, c: &Nat) -> Nat {
        let b = self.b;
        self.reduce(textbook_mul(b, a, c))
    }

    /// Scale a canonical four-word element by a one-word constant.
    pub fn scale_word(&self, coefficient: u64, x: &Nat) -> Nat {
        let b = self.b;
        let product = textbook_mul(b, &small(b, coefficient), x);
        // The exact product fits in five words. All reducers accept eight.
        self.reduce(product.zero_extend(b, 8))
    }

    pub fn square(&self, x: &Nat) -> Nat {
        self.reduce(textbook_square(self.b, x))
    }

    fn reduce(&self, x: Nat) -> Nat {
        let b = self.b;
        match self.mode {
            Reduction::Zero => unreachable!("zero-remainder windows own their product relations"),
            Reduction::Fold255 => fold255(b, &x, &self.p),
            Reduction::Hint | Reduction::Carry | Reduction::Relation => {
                folded_hint(b, &x, &self.p, None)
            }
            Reduction::Generic | Reduction::DoubleP => {
                let double = self.mode == Reduction::DoubleP;
                let m = if double {
                    constant(b, &(prime() << 1usize))
                } else {
                    self.p.clone()
                };
                let (q, r) = BigUintDivideHint::call(b, &x.limbs, &m.limbs);
                // Only these four words enter the integer identity. floor((p-1)^2/p) < p.
                let q = Nat {
                    limbs: q[..4].to_vec(),
                };
                let r = Nat { limbs: r };
                canonical(b, &r, &m);
                if double {
                    PseudoMersenneModReduce::new(b, &x, 256, &small(b, 38), &q, &r).constrain(b);
                    reduce_once(b, &r, &self.p)
                } else {
                    ModReduce::new(b, x, m, q, r.clone());
                    r
                }
            }
        }
    }

    pub fn zero_remainder(&self) -> bool {
        self.mode == Reduction::Zero
    }

    pub fn direct_relation(&self) -> bool {
        self.mode == Reduction::Relation
    }

    /// Requires canonical x, y and result. In Relation mode the high bit of result
    /// must already be clear: folded_hint uses disjoint bit fields for result + 2^255 e.
    /// A caller accepting an external result must call bound() before passing it here.
    pub fn product_equals(&self, x: &Nat, y: &Nat, result: &Nat) {
        if self.direct_relation() {
            folded_hint(self.b, &textbook_mul(self.b, x, y), &self.p, Some(result));
        } else {
            assert_eq(self.b, "product identity", &self.mul(x, y), result);
        }
    }

    /// Check x*d = n in F_p, including d != 0. Both operands must be canonical.
    /// In particular n becomes the supplied remainder in Relation mode. Current
    /// callers obtain it from canonical arithmetic or check its range explicitly.
    pub fn div(&self, n: &Nat, d: &Nat) -> Nat {
        let b = self.b;
        b.assert_false("nonzero denominator", d.is_zero(b));
        let (_, limbs) = ModDivideHint::call(b, &n.limbs, &d.limbs, &self.p.limbs);
        let x = Nat { limbs };
        self.bound(&x);
        self.product_equals(&x, d, n);
        x
    }
}

pub fn digit(b: &Builder, words: &[Wire], start: usize, bits: usize) -> Wire {
    let pos = start % 64;
    let lo = b.shr(words[start / 64], pos as u32);
    if pos + bits <= 64 {
        return lo;
    }
    b.bxor(lo, b.shl(words[start / 64 + 1], (64 - pos) as u32))
}
