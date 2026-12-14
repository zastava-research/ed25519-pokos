//! Unsigned fixed-position windows with an implicit clamping offset.
use binius_circuits::{
    bignum::{BigUint as Nat, assert_eq},
    bytes::swap_bytes,
    multiplexer::multi_wire_multiplex,
    sha512::sha512_fixed,
};
use binius_frontend::{CircuitBuilder as Builder, Wire};
use num_bigint::BigUint;

use crate::field::{Field, constant, digit, prime};

#[derive(Clone)]
pub struct Point {
    pub x: BigUint,
    pub y: BigUint,
}

impl Point {
    fn identity() -> Self {
        Self {
            x: 0u8.into(),
            y: 1u8.into(),
        }
    }
    fn base() -> Self {
        Self {
            x: "15112221349535400772501151409588531511454012693041857206046113283949847762202"
                .parse()
                .unwrap(),
            y: "46316835694926478169428394003475163141307993866256225615783033603165251855960"
                .parse()
                .unwrap(),
        }
    }

    /// Public precomputation only. Independent RFC output bytes anchor the constants.
    fn plus(&self, q: &Self, p: &BigUint, d: &BigUint) -> Self {
        let xx = &self.x * &q.x % p;
        let yy = &self.y * &q.y % p;
        let t = d * &xx * &yy % p;
        let dx = (&t + 1u8).modinv(p).unwrap();
        let dy = (p + 1u8 - &t).modinv(p).unwrap();
        Self {
            x: (&self.x * &q.y + &self.y * &q.x) * dx % p,
            y: (yy + xx) * dy % p,
        }
    }
}

fn curve_d(p: &BigUint) -> BigUint {
    (p - 121665u32) * BigUint::from(121666u32).modinv(p).unwrap() % p
}

struct Niels {
    minus: Nat,
    plus: Nat,
    product: Nat,
}

fn lookup(
    b: &Builder,
    base: &Point,
    selector: Wire,
    width: usize,
    p: &BigUint,
    d: &BigUint,
) -> Niels {
    let mut point = Point::identity();
    let mut rows = Vec::new();
    for _ in 0..(1usize << width) {
        let minus = (&point.y + p - &point.x) % p;
        let plus = (&point.y + &point.x) % p;
        let product = (2u8 * d * &point.x * &point.y) % p;
        let row: Vec<_> = [minus, plus, product]
            .iter()
            .flat_map(|v| constant(b, v).limbs)
            .collect();
        rows.push(row);
        point = point.plus(base, p, d);
    }
    let slices: Vec<_> = rows.iter().map(Vec::as_slice).collect();
    let words = multi_wire_multiplex(b, &slices, selector);
    Niels {
        minus: Nat {
            limbs: words[..4].to_vec(),
        },
        plus: Nat {
            limbs: words[4..8].to_vec(),
        },
        product: Nat {
            limbs: words[8..].to_vec(),
        },
    }
}

#[derive(Copy, Clone, Debug, PartialEq)]
// Keep the arithmetic module shared with the measured controls.
#[allow(dead_code)]
pub enum Coordinates {
    Extended,
    Affine,
    Coset,
    Odd,
    OddTorsionFree,
    UnsignedTorsionFree,
    OddMask,
    OddPacked,
}

struct Accumulator {
    x: Nat,
    y: Nat,
    z: Nat,
    t: Nat,
}

impl Accumulator {
    fn mixed_add(&self, f: &Field, q: &Niels, coordinates: Coordinates) -> Self {
        let a = f.mul(&f.sub(&self.y, &self.x), &q.minus);
        let b = f.mul(&f.add(&self.y, &self.x), &q.plus);
        let c = f.mul(&self.t, &q.product);
        let d = f.add(&self.z, &self.z);
        let e = f.sub(&b, &a);
        let minus = f.sub(&d, &c);
        let plus = f.add(&d, &c);
        let h = f.add(&b, &a);
        match coordinates {
            Coordinates::Coset
            | Coordinates::Odd
            | Coordinates::OddTorsionFree
            | Coordinates::UnsignedTorsionFree
            | Coordinates::OddMask
            | Coordinates::OddPacked => {
                unreachable!("separate Weierstrass addition")
            }
            Coordinates::Extended => Self {
                x: f.mul(&e, &minus),
                y: f.mul(&plus, &h),
                z: f.mul(&minus, &plus),
                t: f.mul(&e, &h),
            },
            Coordinates::Affine => {
                let x = f.div(&e, &plus);
                let y = f.div(&h, &minus);
                let t = f.mul(&x, &y);
                Self {
                    x,
                    y,
                    t,
                    z: self.z.clone(),
                }
            }
        }
    }
}

/// RFC 8032 leaves bits 3..=253 variable, in little-endian bit order.
pub fn digest_words(b: &Builder, seed: &[Wire]) -> Vec<Wire> {
    sha512_fixed(b, seed, 32)[..4]
        .iter()
        .map(|&w| swap_bytes(b, w))
        .collect()
}

pub fn fixed_base(f: &Field, raw: &[Wire], width: usize, coordinates: Coordinates, pubkey: &Nat) {
    let b = f.b;
    let p = prime();
    let d = curve_d(&p);
    let mut powers = vec![Point::base()];
    for i in 0..254 {
        powers.push(powers[i].plus(&powers[i], &p, &d));
    }
    if matches!(
        coordinates,
        Coordinates::Coset
            | Coordinates::Odd
            | Coordinates::OddTorsionFree
            | Coordinates::UnsignedTorsionFree
            | Coordinates::OddMask
            | Coordinates::OddPacked
    ) {
        let free = matches!(
            coordinates,
            Coordinates::OddTorsionFree | Coordinates::UnsignedTorsionFree
        );
        let (x, y) = if coordinates == Coordinates::UnsignedTorsionFree {
            unsigned_chord_mul(f, raw, width, &powers, &p, &d)
        } else {
            chord_mul(f, raw, width, &powers, &p, &d, coordinates)
        };
        if f.zero_remainder() {
            crate::zero_remainder::endpoint(f, &x, &y, pubkey, free);
            return;
        }
        let beta = constant(b, &(&p - 486664u32));
        let yn = if free {
            f.sub(&x, &beta)
        } else {
            f.sub(&beta, &x)
        };
        let yd = f.add(&beta, &x);
        let scaled = f.scale_word(486664, &x);
        let x_num = if free {
            f.sub(&constant(b, &BigUint::ZERO), &scaled)
        } else {
            scaled
        };
        let ed_x = f.div(&x_num, &y);
        if f.direct_relation() {
            // Recover only x. Check y from the untrusted compressed input against the endpoint.
            let mut ed_y = pubkey.clone();
            ed_y.limbs[3] = b.band(ed_y.limbs[3], b.add_constant_64(u64::MAX >> 1));
            f.bound(&ed_y);
            b.assert_false("encoding denominator", yd.is_zero(b));
            f.product_equals(&ed_y, &yd, &yn);
            b.assert_eq(
                "canonical x parity",
                b.shl(ed_x.limbs[0], 63),
                b.band(pubkey.limbs[3], b.add_constant_64(1u64 << 63)),
            );
        } else {
            compress(b, ed_x, f.div(&yn, &yd), pubkey);
        }
        return;
    }
    let offset = &powers[254];
    let mut acc = Accumulator {
        x: constant(b, &offset.x),
        y: constant(b, &offset.y),
        z: constant(b, &1u8.into()),
        t: constant(b, &(&offset.x * &offset.y % &p)),
    };
    for start in (3..254).step_by(width) {
        let bits = width.min(254 - start);
        let q = lookup(b, &powers[start], digit(b, raw, start, bits), bits, &p, &d);
        acc = acc.mixed_add(f, &q, coordinates);
    }
    // Canonical x and y make x parity and y's 255-bit encoding unambiguous.
    let (x, y) = match coordinates {
        Coordinates::Extended => (f.div(&acc.x, &acc.z), f.div(&acc.y, &acc.z)),
        Coordinates::Affine => (acc.x, acc.y),
        Coordinates::Coset
        | Coordinates::Odd
        | Coordinates::OddTorsionFree
        | Coordinates::UnsignedTorsionFree
        | Coordinates::OddMask
        | Coordinates::OddPacked => {
            unreachable!()
        }
    };
    compress(b, x, y, pubkey);
}

fn compress(b: &Builder, x: Nat, y: Nat, pubkey: &Nat) {
    let mut encoded = y;
    encoded.limbs[3] = b.bxor(encoded.limbs[3], b.shl(x.limbs[0], 63));
    assert_eq(b, "compressed Ed25519 public key", &encoded, pubkey);
}

/// X = beta*u, Y = beta^2*v for Montgomery beta*v^2 = u^3 + A*u^2 + u.
/// T=(0,-1) maps to (0,0). The identity at infinity is excluded from all tables.
fn weierstrass_point(q: &Point, p: &BigUint, beta: &BigUint) -> (BigUint, BigUint) {
    if q.x == BigUint::ZERO {
        assert_eq!(&q.y + 1u8, *p);
        return (BigUint::ZERO, BigUint::ZERO);
    }
    let u = (1u8 + &q.y) * (p + 1u8 - &q.y).modinv(p).unwrap() % p;
    let x = beta * &u % p;
    let y = beta * &x * q.x.modinv(p).unwrap() % p;
    (x, y)
}

// A shift turns the chosen selector bit into a word mask. This ablation uses
// the same lookup table as Odd, but lowers to word AND/XOR instead of select.
fn masked_lookup(b: &Builder, mut rows: Vec<Vec<Wire>>, index: Wire) -> Vec<Wire> {
    let mut bit = 0;
    while rows.len() > 1 {
        let mask = b.sar(b.shl(index, 63 - bit), 63);
        rows = rows
            .chunks_exact(2)
            .map(|pair| {
                pair[0]
                    .iter()
                    .zip(&pair[1])
                    .map(|(&l, &r)| b.bxor(l, b.band(mask, b.bxor(l, r))))
                    .collect()
            })
            .collect();
        bit += 1;
    }
    rows.pop().unwrap()
}

/// A digest bit selects two 64-bit words with one GF(2^128) product.
fn packed_select(b: &Builder, bit: Wire, left: &[Wire], right: &[Wire]) -> Vec<Wire> {
    let zero = b.add_constant_64(0);
    assert_eq!(left.len(), right.len());
    assert_eq!(left.len() % 2, 0);
    let mut result = Vec::with_capacity(left.len());
    for (a, c) in left.chunks_exact(2).zip(right.chunks_exact(2)) {
        let (lo, hi) = b.bmul(bit, zero, b.bxor(a[0], c[0]), b.bxor(a[1], c[1]));
        result.extend([b.bxor(lo, a[0]), b.bxor(hi, a[1])]);
    }
    result
}

fn packed_lookup(b: &Builder, mut rows: Vec<Vec<Wire>>, index: Wire) -> Vec<Wire> {
    let one = b.add_constant_64(1);
    let mut level = 0;
    while rows.len() > 1 {
        let bit = b.band(b.shr(index, level), one);
        rows = rows
            .chunks_exact(2)
            .map(|p| packed_select(b, bit, &p[0], &p[1]))
            .collect();
        level += 1;
    }
    rows.pop().unwrap()
}

fn ordinary_chord(f: &Field, x: &Nat, y: &Nat, qx: &Nat, qy: &Nat, alpha: &Nat) -> (Nat, Nat) {
    let slope = f.div(&f.sub(qy, y), &f.sub(qx, x));
    let next_x = f.sub(&f.sub(&f.sub(&f.square(&slope), alpha), x), qx);
    let next_y = f.sub(&f.mul(&slope, &f.sub(x, &next_x)), y);
    (next_x, next_y)
}

/// Unsigned fixed-position control. A zero digit uses a finite dummy chord and
/// retains both old coordinates. The dummy obeys the same distinct-X bounds.
fn unsigned_chord_mul(
    f: &Field,
    raw: &[Wire],
    width: usize,
    powers: &[Point],
    p: &BigUint,
    d: &BigUint,
) -> (Nat, Nat) {
    let b = f.b;
    let beta = p - 486664u32;
    let alpha = constant(b, &(486662u32 * &beta % p));
    let zero_bias = f
        .zero_remainder()
        .then(|| crate::zero_remainder::positive_bias(b, p));
    let (x0, y0) = weierstrass_point(&powers[254], p, &beta);
    let (mut x, mut y) = (constant(b, &x0), constant(b, &y0));
    for start in (3..254).step_by(width) {
        let bits = width.min(254 - start);
        let size = 1usize << bits;
        // digit() leaves higher bits in its word. Both the table and skip
        // predicate must read exactly this window, including at a limb boundary.
        let index = b.band(
            digit(b, raw, start, bits),
            b.add_constant_64((size - 1) as u64),
        );
        let skip = b.icmp_eq(index, b.add_constant_64(0));
        let base = &powers[start];
        let mut point = base.clone();
        let mut rows = Vec::with_capacity(size);
        for coefficient in 1..size {
            let (qx, qy) = weierstrass_point(&point, p, &beta);
            let (qx, qy) = if f.zero_remainder() {
                (crate::zero_remainder::high_x(&qx, p), p - qy)
            } else {
                (qx, qy)
            };
            let row = [constant(b, &qx).limbs, constant(b, &qy).limbs].concat();
            if coefficient == 1 {
                rows.push(row.clone()); // The digit-zero candidate is [2^start]B.
            }
            rows.push(row);
            point = point.plus(base, p, d);
        }
        let slices: Vec<_> = rows.iter().map(Vec::as_slice).collect();
        let selected = multi_wire_multiplex(b, &slices, index);
        let qx = Nat {
            limbs: selected[..4].to_vec(),
        };
        let qy = Nat {
            limbs: selected[4..].to_vec(),
        };
        let (next_x, next_y) = if let Some(bias) = &zero_bias {
            crate::zero_remainder::chord(f, &x, &y, &qx, &qy, bias)
        } else {
            ordinary_chord(f, &x, &y, &qx, &qy, &alpha)
        };
        x = binius_circuits::bignum::select(b, skip, &x, &next_x);
        y = binius_circuits::bignum::select(b, skip, &y, &next_y);
    }
    (x, y)
}

fn chord_mul(
    f: &Field,
    raw: &[Wire],
    width: usize,
    powers: &[Point],
    p: &BigUint,
    d: &BigUint,
    method: Coordinates,
) -> (Nat, Nat) {
    let b = f.b;
    let beta = p - 486664u32;
    let alpha = constant(b, &(486662u32 * &beta % p));
    let zero_bias = f
        .zero_remainder()
        .then(|| crate::zero_remainder::positive_bias(b, p));
    // Deposit one copy of each window base into its table. Subtract the same sum
    // from the public start. The translated variants then add T by negating both coordinates.
    let odd = method != Coordinates::Coset;
    let mut origin = powers[254].clone();
    if odd {
        // Sum_j (2^w_j-1) 2^(start_j-1) = 2^253 - 4, including a short last window.
        origin = origin.plus(&powers[253], p, d);
        origin = origin.plus(
            &Point {
                x: p - &powers[2].x,
                y: powers[2].y.clone(),
            },
            p,
            d,
        );
    } else {
        for start in (3..254).step_by(width) {
            let base = &powers[start];
            let neg = Point {
                x: (p - &base.x) % p,
                y: base.y.clone(),
            };
            origin = origin.plus(&neg, p, d);
        }
    }
    if method != Coordinates::OddTorsionFree {
        origin = Point {
            x: (p - &origin.x) % p,
            y: (p - &origin.y) % p,
        };
    }
    let (x0, y0) = weierstrass_point(&origin, p, &beta);
    let (mut x, mut y) = (constant(b, &x0), constant(b, &y0));
    for start in (3..254).step_by(width) {
        let bits = width.min(254 - start);
        let base = &powers[start];
        let j = digit(b, raw, start, bits);
        let mut point = if odd {
            powers[start - 1].clone()
        } else {
            base.clone()
        };
        let mut rows = Vec::new();
        for _ in 0..(1usize << (bits - usize::from(odd))) {
            let (qx, qy) = weierstrass_point(&point, p, &beta);
            let qx = if f.zero_remainder() {
                crate::zero_remainder::high_x(&qx, p)
            } else {
                qx
            };
            rows.push([constant(b, &qx).limbs, constant(b, &qy).limbs].concat());
            point = point.plus(base, p, d);
        }
        // s=2j+1-2^bits. Its high bit selects a sign; complementing the low
        // bits for a negative digit gives the index of its odd magnitude.
        let positive = b.shl(j, (64 - bits) as u32);
        let index = if odd {
            b.bxor(j, b.bnot(b.sar(positive, 63)))
        } else {
            j
        };
        let selected = if method == Coordinates::OddMask {
            masked_lookup(b, rows, index)
        } else if method == Coordinates::OddPacked {
            packed_lookup(b, rows, index)
        } else {
            let slices: Vec<_> = rows.iter().map(Vec::as_slice).collect();
            multi_wire_multiplex(b, &slices, index)
        };
        let qx = Nat {
            limbs: selected[..4].to_vec(),
        };
        let qy = Nat {
            limbs: selected[4..].to_vec(),
        };
        let qy = if odd {
            // qy is nonzero for every nonidentity odd-order table point.
            let neg = binius_circuits::bignum::sub(b, &f.p, &qy);
            // The zero-remainder equation uses minus the signed table ordinate.
            let (left, right) = if f.zero_remainder() {
                (&qy, &neg)
            } else {
                (&neg, &qy)
            };
            if method == Coordinates::OddPacked {
                Nat {
                    limbs: packed_select(b, b.shr(positive, 63), &left.limbs, &right.limbs),
                }
            } else {
                binius_circuits::bignum::select(b, positive, right, left)
            }
        } else {
            qy
        };
        if let Some(bias) = &zero_bias {
            (x, y) = crate::zero_remainder::chord(f, &x, &y, &qx, &qy, bias);
            continue;
        }
        // Distinct X follows from the torsion coset or the two clamped prefix bounds.
        (x, y) = ordinary_chord(f, &x, &y, &qx, &qy, &alpha);
    }
    (x, y)
}
