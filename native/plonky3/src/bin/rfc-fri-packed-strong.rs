//! RFC 8032. The public input is the compressed key.
const ARM: &str = "packed-strong";
use num_bigint::{BigInt, BigUint, Sign};
use p3_air::symbolic::AirLayout;
use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_fri::{FriParameters, HidingFriPcs};
use p3_koala_bear::KoalaBear;
use p3_matrix::dense::RowMajorMatrix;
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_uni_stark::{
    StarkConfig, get_max_constraint_degree, prove_with_preprocessed, setup_preprocessed,
    verify_with_preprocessed,
};
use rand::{SeedableRng, rngs::StdRng};
use std::time::Instant;
// Hash framing for the degree-eight prime-field experiment.
use p3_challenger::{HashChallenger, SerializingChallenger32};
use p3_field::extension::BinomialExtensionField;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_symmetric::{CryptographicHasher, PseudoCompressionFunction};

type Val = KoalaBear;
type Challenge = BinomialExtensionField<Val, 8>;
type DigestWords = [u64; 8];
type ValMmcs = MerkleTreeHidingMmcs<Val, u64, LeafHash, NodeHash, StdRng, 2, 8, 9>;
type ChallengeMmcs = ExtensionMmcs<Val, Challenge, ValMmcs>;
type Challenger = SerializingChallenger32<Val, HashChallenger<u8, ByteHash, 64>>;
type Pcs = HidingFriPcs<Val, Radix2DitParallel<Val>, ValMmcs, ChallengeMmcs, StdRng>;
type Config = StarkConfig<Pcs, Challenge, Challenger>;

#[derive(Clone, Copy)]
struct Profile {
    log_rate: usize,
    queries: usize,
    grind: usize,
}
fn sha512_parts(parts: &[&[u8]]) -> [u8; 64] {
    use sha2::Digest;
    let mut h = sha2::Sha512::new();
    for part in parts {
        h.update(part);
    }
    h.finalize().into()
}
fn wide_initial(intent: &[u8]) -> [u8; 64] {
    sha512_parts(&[
        b"Zastava/p3-wide-sha512/intent/v1\0",
        &(intent.len() as u32).to_le_bytes(),
        intent,
    ])
}
fn words(d: [u8; 64]) -> DigestWords {
    core::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap()))
}
#[derive(Clone, Copy, Debug)]
struct LeafHash;
impl CryptographicHasher<Val, DigestWords> for LeafHash {
    fn hash_iter<I: IntoIterator<Item = Val>>(&self, input: I) -> DigestWords {
        let it = input.into_iter();
        let mut data = Vec::with_capacity(it.size_hint().0.saturating_mul(4));
        for v in it {
            data.extend_from_slice(&v.to_unique_u32().to_le_bytes());
        }
        words(sha512_parts(&[&[0], &data]))
    }
}
#[derive(Clone, Copy, Debug)]
struct NodeHash;
impl PseudoCompressionFunction<DigestWords, 2> for NodeHash {
    fn compress(&self, input: [DigestWords; 2]) -> DigestWords {
        let mut bytes = [0; 128];
        for (dst, w) in bytes.chunks_exact_mut(8).zip(input.into_iter().flatten()) {
            dst.copy_from_slice(&w.to_le_bytes());
        }
        words(sha512_parts(&[&[1], &bytes]))
    }
}
#[derive(Clone, Copy, Debug)]
struct ByteHash;
impl CryptographicHasher<u8, [u8; 64]> for ByteHash {
    fn hash_iter<I: IntoIterator<Item = u8>>(&self, input: I) -> [u8; 64] {
        let data: Vec<_> = input.into_iter().collect();
        sha512_parts(&[&[2], &data])
    }
    fn hash_iter_slices<'a, I: IntoIterator<Item = &'a [u8]>>(&self, input: I) -> [u8; 64] {
        let data: Vec<_> = input.into_iter().flatten().copied().collect();
        sha512_parts(&[&[2], &data])
    }
}
fn config(initial: &[u8], public_key_seed: Option<u64>, p: Profile) -> Config {
    let mut seeder = match public_key_seed {
        Some(s) => StdRng::seed_from_u64(s),
        None => StdRng::from_rng(&mut rand::rng()),
    };
    let tree = ValMmcs::new(LeafHash, NodeHash, 0, StdRng::from_rng(&mut seeder));
    let fri = FriParameters {
        log_blowup: p.log_rate,
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: p.queries,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: p.grind,
        query_proof_of_work_bits: p.grind,
        mmcs: ChallengeMmcs::new(tree.clone()),
    };
    let pcs = Pcs::new(
        Radix2DitParallel::default(),
        tree,
        fri,
        8,
        StdRng::from_rng(&mut seeder),
    );
    Config::new(
        pcs,
        Challenger::new(HashChallenger::new(initial.to_vec(), ByteHash)),
    )
}
// ------------------------------------------------------------------ native curve
struct Ctx {
    p: BigUint,
    d: BigUint,
    beta: BigUint,
    alpha: BigUint,
    pw: Vec<(BigUint, BigUint)>,
}

fn inv(a: &BigUint, p: &BigUint) -> BigUint {
    a.modpow(&(p - 2u8), p)
}

impl Ctx {
    fn new() -> Self {
        let p = (BigUint::from(1u8) << 255usize) - 19u8;
        let d = (&p - 121665u32) * inv(&BigUint::from(121666u32), &p) % &p;
        let beta = &p - 486664u32;
        let alpha = BigUint::from(486662u32) * &beta % &p;
        let b = (
            "15112221349535400772501151409588531511454012693041857206046113283949847762202"
                .parse()
                .unwrap(),
            "46316835694926478169428394003475163141307993866256225615783033603165251855960"
                .parse()
                .unwrap(),
        );
        let mut c = Ctx {
            p,
            d,
            beta,
            alpha,
            pw: vec![b],
        };
        for i in 0..254 {
            let q = c.add(&c.pw[i], &c.pw[i]);
            c.pw.push(q);
        }
        c
    }
    fn add(&self, a: &(BigUint, BigUint), b: &(BigUint, BigUint)) -> (BigUint, BigUint) {
        let p = &self.p;
        let xx = &a.0 * &b.0 % p;
        let yy = &a.1 * &b.1 % p;
        let t = &self.d * &xx % p * &yy % p;
        (
            (&a.0 * &b.1 + &a.1 * &b.0) % p * inv(&(&t + 1u8), p) % p,
            (&yy + &xx) % p * inv(&((p + 1u8) - &t), p) % p,
        )
    }
    fn mul(&self, k: &BigUint) -> (BigUint, BigUint) {
        let mut acc = (BigUint::from(0u8), BigUint::from(1u8));
        for i in 0..k.bits() as usize {
            if k.bit(i as u64) {
                acc = self.add(&acc, &self.pw[i]);
            }
        }
        acc
    }
    fn wpoint(&self, e: &(BigUint, BigUint)) -> (BigUint, BigUint) {
        let p = &self.p;
        assert!(e.0 != BigUint::from(0u8));
        let u = (&e.1 + 1u8) * inv(&((p + 1u8) - &e.1), p) % p;
        let x = &self.beta * u % p;
        let y = &self.beta * &x % p * inv(&e.0, p) % p;
        (x, y)
    }
}

fn bytes(n: &BigUint) -> [u64; 32] {
    let mut o = [0u64; 32];
    for (i, b) in n.to_bytes_le().iter().enumerate() {
        o[i] = *b as u64;
    }
    o
}

/// (start bit, width) for rows 0..62.
fn windows() -> Vec<(usize, usize)> {
    let mut w: Vec<(usize, usize)> = (0..62).map(|t| (3 + 4 * t, 4)).collect();
    w.push((251, 3));
    w
}

// ------------------------------------------------------------------ stacked layout
const ROWS: usize = 512;
const DEGREE_BITS: usize = 9;
const R0: usize = 0; // shift register; digest bits a_3..a_253 at row 80
const NR: usize = 251;
const SX: usize = 251; // digest bits 0, 1, 2, 254, 255 (row 80)
const WORDS: usize = 4;
const SCALAR_BITS: usize = 4;
const XIN: usize = WORDS + 9;
const YIN: usize = XIN + 32;
const TOP: usize = YIN + 32;
const I0: usize = TOP + 1;
const OH: usize = I0 + 3;
const USEL: usize = OH + 8;
const NSEL: usize = USEL + 32;
const LAMB: usize = NSEL + 32;
const XPB: usize = LAMB + 128;
const YPB: usize = XPB + 128;
const CAR: usize = YPB + 128;
const CARRY_OFFSETS: [usize; 97] = [
    0, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170, 180, 190, 200,
    210, 220, 229, 238, 247, 256, 265, 274, 283, 291, 299, 307, 317, 327, 337, 347, 356, 365, 374,
    383, 392, 401, 410, 419, 428, 437, 446, 455, 464, 473, 482, 491, 500, 509, 518, 527, 535, 543,
    551, 559, 567, 575, 582, 589, 599, 609, 619, 629, 639, 649, 659, 669, 679, 689, 699, 709, 719,
    729, 739, 749, 759, 768, 777, 786, 795, 804, 813, 822, 831, 840, 849, 858, 866, 874, 882, 890,
];
const CARRY_BIASES: [u64; 96] = [
    290956, 281520, 272085, 262650, 253215, 243780, 234345, 224910, 215475, 206040, 196605, 187170,
    177735, 168300, 158865, 149430, 139995, 130560, 121125, 111690, 102255, 92820, 83385, 73950,
    64515, 55080, 45645, 36210, 26775, 17340, 10337, 15828, 2345, 257, 124, 124, 124, 124, 124,
    124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124,
    124, 124, 124, 124, 124, 240, 290955, 281519, 272084, 262649, 253214, 243779, 234344, 224909,
    215474, 206039, 196604, 187169, 177734, 168299, 158864, 149429, 139994, 130559, 121124, 111689,
    102254, 92819, 83384, 73949, 64514, 55079, 45644, 36209, 26774, 17339, 10336, 15827,
];
const WIDTH: usize = CAR + CARRY_OFFSETS[96];
// SHA overlay on [LAMB, SHA_END) in rows 0..80 (all bit columns).
const SA: usize = 256;
const SW: usize = SA + 512;
// Only words 1 and 14 enter bitwise small-sigma functions.
const fn schedule_start(word: usize) -> usize {
    SW + 32 * word + 32 * ((word > 1) as usize + (word > 14) as usize)
}
const fn word_bits(word: usize) -> bool {
    word == 1 || word == 14
}
const SCW: usize = SW + 576;
const SCA: usize = SCW + 12;
const SCE: usize = SCA + 12;
const SHC: usize = SCE + 12;
const SHA_END: usize = SHC + 16;
const _: () = assert!(SHA_END <= WIDTH);

const KBITS: usize = YPB;
const Y31: usize = YPB + 32;
const SBIT: usize = YPB + 39;
const CURVE0: usize = 81;
const NWIN: usize = 63;
const ENDROW: usize = CURVE0 + NWIN;
// Preprocessed columns: 8 table entries x (U, QY) x 32 bytes, then selectors and K limbs.
// The negated ordinate is not stored: N = QY + top * (p_bytes - 2 QY), a signed-digit
// representation of p - QY (digits in [-255, 255]); the zero-remainder carries absorb it.
const P_SIG: usize = 512;
const P_CACT: usize = 513;
const P_CFIRST: usize = 514;
const P_SACT: usize = 515;
const P_AT80: usize = 516;
const P_END: usize = 517;
const P_K: usize = 518;
const PW: usize = 522;
/// Little-endian bytes of p = 2^255 - 19.
const PB: [u64; 32] = {
    let mut b = [0xffu64; 32];
    b[0] = 0xed;
    b[31] = 0x7f;
    b
};

fn hcol(wi: usize, q: usize) -> usize {
    let m = 8 * wi + (7 - q / 8);
    let kbit = 8 * m + q % 8;
    match kbit {
        3..=253 => R0 + kbit - 3,
        0 | 1 | 2 => SX + kbit,
        254 => SX + 3,
        255 => SX + 4,
        _ => unreachable!(),
    }
}

struct StackAir {
    prep: RowMajorMatrix<Val>,
    alpha: [u64; 32],
    beta: [u64; 32],
    start: ([u64; 32], [u64; 32]),
    iv: [u64; 8],
}

impl BaseAir<Val> for StackAir {
    fn width(&self) -> usize {
        WIDTH
    }
    fn num_public_values(&self) -> usize {
        32
    }
    fn preprocessed_width(&self) -> usize {
        PW
    }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<Val>> {
        Some(self.prep.clone())
    }
    /// The AIR reads only the current preprocessed row, so it is opened at zeta only.
    fn preprocessed_next_row_columns(&self) -> Vec<usize> {
        Vec::new()
    }
}
fn conv<E: Clone + core::ops::Add<Output = E> + core::ops::Mul<Output = E>>(
    a: &[E],
    b: &[E],
    j: usize,
    zero: E,
    k38: E,
) -> E {
    let mut acc = zero;
    for i in 0..32 {
        if i <= j {
            acc = acc + a[i].clone() * b[j - i].clone();
        }
        if j + 32 - i < 32 {
            acc = acc + a[i].clone() * b[j + 32 - i].clone() * k38.clone();
        }
    }
    acc
}

impl<AB: AirBuilder<F = Val>> Air<AB> for StackAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let pre: Vec<AB::Var> = builder.preprocessed().current_slice().to_vec();
        let pis: Vec<AB::PublicVar> = builder.public_values().to_vec();
        let lo: Vec<AB::Var> = main.current_slice().to_vec();
        let nx: Vec<AB::Var> = main.next_slice().to_vec();
        let k = |v: u64| AB::Expr::from_u64(v);
        let e = |v: AB::Var| -> AB::Expr { v.into() };
        let pv = |i: usize| -> AB::Expr { pre[i].into() };
        let one = AB::Expr::ONE;
        let (cact, sigma, sact, at80, pend, cfirst) = (
            pv(P_CACT),
            pv(P_SIG),
            pv(P_SACT),
            pv(P_AT80),
            pv(P_END),
            pv(P_CFIRST),
        );

        // Digit ranges are unconditional. Every overlapping SHA or digest bit is also a valid digit.
        for col in LAMB..WIDTH {
            let v = e(lo[col]);
            builder.assert_zero(
                v.clone() * (v.clone() - one.clone()) * (v.clone() - k(2)) * (v - k(3)),
            );
        }
        let boolean = |v: AB::Expr| v.clone() * (v - one.clone());
        for col in 0..SCALAR_BITS {
            builder.assert_bool(lo[col]);
        }
        for col in SCALAR_BITS..256 {
            builder.assert_zero(at80.clone() * boolean(e(lo[col])));
        }
        for col in TOP..USEL {
            builder.assert_zero(cact.clone() * boolean(e(lo[col])));
        }
        let sha = sact.clone() + at80.clone();
        for col in (SA..SW)
            .chain(schedule_start(1)..schedule_start(1) + 64)
            .chain(schedule_start(14)..schedule_start(14) + 64)
            .chain(SCW..SHA_END)
        {
            builder.assert_zero(sha.clone() * boolean(e(lo[col])));
        }
        // XPB represents 255 bits; its highest radix-four digit is a single bit.
        builder.assert_zero((cact.clone() + pend.clone()) * boolean(e(lo[XPB + 127])));
        for col in (KBITS..KBITS + 31).chain(Y31..=SBIT) {
            builder.assert_zero(pend.clone() * boolean(e(lo[col])));
        }

        // ---- curve rows: digits, one-hot selection from preprocessed tables ----
        let r = |i: usize| e(lo[R0 + i]);
        let top = e(lo[TOP]);
        builder.assert_zero(
            cact.clone()
                * (top.clone() - (one.clone() - sigma.clone()) * r(3) - sigma.clone() * r(2)),
        );
        let xnor = |a: AB::Expr, b: AB::Expr| one.clone() - a.clone() - b.clone() + a * b * k(2);
        builder.assert_zero(cact.clone() * (e(lo[I0]) - xnor(r(0), top.clone())));
        builder.assert_zero(cact.clone() * (e(lo[I0 + 1]) - xnor(r(1), top.clone())));
        builder.assert_zero(
            cact.clone()
                * (e(lo[I0 + 2]) - (one.clone() - sigma.clone()) * xnor(r(2), top.clone())),
        );
        let ib: Vec<AB::Expr> = (0..3).map(|b| e(lo[I0 + b])).collect();
        for en in 0..8 {
            let prod = (0..3).fold(one.clone(), |acc, b| {
                acc * if (en >> b) & 1 == 1 {
                    ib[b].clone()
                } else {
                    one.clone() - ib[b].clone()
                }
            });
            builder.assert_zero(cact.clone() * (e(lo[OH + en]) - prod));
        }
        for j in 0..32 {
            let (mut u, mut qy) = (AB::Expr::ZERO, AB::Expr::ZERO);
            for en in 0..8 {
                let w = e(lo[OH + en]);
                u += w.clone() * pv(64 * en + j);
                qy += w * pv(64 * en + 32 + j);
            }
            builder.assert_zero(cact.clone() * (e(lo[USEL + j]) - u));
            builder.assert_zero(
                cact.clone()
                    * (e(lo[NSEL + j]) - qy.clone() - top.clone() * (k(PB[j]) - qy * k(2))),
            );
        }
        let bytes4 = |base: usize| -> Vec<AB::Expr> {
            (0..32)
                .map(|j| {
                    (0..4).fold(AB::Expr::ZERO, |v, d| {
                        v + e(lo[base + 4 * j + d]) * k(1 << (2 * d))
                    })
                })
                .collect()
        };
        let lam = bytes4(LAMB);
        let xp = bytes4(XPB);
        let yp = bytes4(YPB);
        let x: Vec<AB::Expr> = (0..32).map(|j| e(lo[XIN + j])).collect();
        let y: Vec<AB::Expr> = (0..32).map(|j| e(lo[YIN + j])).collect();
        let u: Vec<AB::Expr> = (0..32).map(|j| e(lo[USEL + j])).collect();
        let n: Vec<AB::Expr> = (0..32).map(|j| e(lo[NSEL + j])).collect();
        let carry = |ch: usize, j: usize| {
            let slot = 32 * ch + j;
            (CARRY_OFFSETS[slot]..CARRY_OFFSETS[slot + 1])
                .enumerate()
                .fold(AB::Expr::ZERO, |a, (t, col)| {
                    a + e(lo[CAR + col]) * k(1 << (2 * t))
                })
                - k(CARRY_BIASES[slot])
        };
        let zero_rows = |d: Vec<AB::Expr>, ch: usize| -> Vec<AB::Expr> {
            d.into_iter()
                .enumerate()
                .map(|(j, dj)| {
                    let cin = if j == 0 {
                        carry(ch, 31) * k(19)
                    } else {
                        carry(ch, j - 1)
                    };
                    dj + cin - carry(ch, j) * k(if j == 31 { 128 } else { 256 })
                })
                .collect()
        };
        {
            let mut d = [Vec::new(), Vec::new(), Vec::new()];
            for j in 0..32 {
                let lx = conv(&lam, &x, j, AB::Expr::ZERO, k(38));
                d[0].push(
                    conv(&lam, &u, j, AB::Expr::ZERO, k(38)) - lx.clone()
                        + y[j].clone()
                        + n[j].clone(),
                );
                d[1].push(
                    conv(&lam, &lam, j, AB::Expr::ZERO, k(38))
                        - x[j].clone()
                        - xp[j].clone()
                        - u[j].clone()
                        - k(self.alpha[j]),
                );
                d[2].push(
                    conv(&lam, &xp, j, AB::Expr::ZERO, k(38)) - lx + y[j].clone() + yp[j].clone(),
                );
            }
            for (ch, dv) in d.into_iter().enumerate() {
                for z in zero_rows(dv, ch) {
                    builder.assert_zero(cact.clone() * z);
                }
            }
        }
        for j in 0..32 {
            builder.assert_zero(cfirst.clone() * (x[j].clone() - k(self.start.0[j])));
            builder.assert_zero(cfirst.clone() * (y[j].clone() - k(self.start.1[j])));
        }

        // ---- SHA-512 rows ----
        let bit = |c: usize| e(lo[c]);
        let nbit = |c: usize| e(nx[c]);
        let st = |w: usize, i: usize| SA + 64 * w + i;
        let schedule_digit = |row: &[AB::Var], word: usize, d: usize| {
            let col = schedule_start(word);
            if word_bits(word) {
                e(row[col + 2 * d]) + e(row[col + 2 * d + 1]) * k(2)
            } else {
                e(row[col + d])
            }
        };
        let schedule_limb = |row: &[AB::Var], word: usize, l: usize| {
            (0..8).fold(AB::Expr::ZERO, |a, d| {
                a + schedule_digit(row, word, 8 * l + d) * k(1 << (2 * d))
            })
        };
        let ww = |word: usize, i: usize| {
            debug_assert!(word_bits(word));
            schedule_start(word) + i
        };
        let xor3 = |a: AB::Expr, b: AB::Expr, c: AB::Expr| {
            a.clone() + b.clone() + c.clone()
                - (a.clone() * b.clone() + a.clone() * c.clone() + b.clone() * c.clone()) * k(2)
                + a * b * c * k(4)
        };
        let word =
            |f: &dyn Fn(usize) -> AB::Expr| -> Vec<AB::Expr> { (0..64).map(|i| f(i)).collect() };
        let rot = |w: usize, i: usize, nn: usize| bit(st(w, (i + nn) % 64));
        let s0 = word(&|i| xor3(rot(0, i, 28), rot(0, i, 34), rot(0, i, 39)));
        let s1 = word(&|i| xor3(rot(4, i, 14), rot(4, i, 18), rot(4, i, 41)));
        let ch = word(&|i| {
            bit(st(4, i)) * bit(st(5, i)) + (one.clone() - bit(st(4, i))) * bit(st(6, i))
        });
        let mj = word(&|i| {
            let (a, b, cc) = (bit(st(0, i)), bit(st(1, i)), bit(st(2, i)));
            a.clone() * b.clone() + a.clone() * cc.clone() + b.clone() * cc.clone()
                - a * b * cc * k(2)
        });
        let wb = |kk: usize, i: usize| {
            if i < 64 {
                bit(ww(kk, i))
            } else {
                AB::Expr::ZERO
            }
        };
        let ss0 = word(&|i| xor3(wb(1, (i + 1) % 64), wb(1, (i + 8) % 64), wb(1, i + 7)));
        let ss1 = word(&|i| xor3(wb(14, (i + 19) % 64), wb(14, (i + 61) % 64), wb(14, i + 6)));
        let limb = |v: &[AB::Expr], l: usize| {
            (0..16).fold(AB::Expr::ZERO, |acc, i| {
                acc + v[16 * l + i].clone() * k(1 << i)
            })
        };
        let colword = |base: usize| -> Vec<AB::Expr> { (0..64).map(|i| bit(base + i)).collect() };
        let ncolword = |base: usize| -> Vec<AB::Expr> { (0..64).map(|i| nbit(base + i)).collect() };
        let c3 = |base: usize, l: usize| {
            (0..3).fold(AB::Expr::ZERO, |acc, b| {
                acc + bit(base + 3 * l + b) * k(1 << b)
            })
        };
        let (wd, wh) = (colword(st(3, 0)), colword(st(7, 0)));

        let (na, ne) = (ncolword(st(0, 0)), ncolword(st(4, 0)));
        {
            let mut tr = builder.when_transition();
            // Curve transitions (rows 81..143 -> 82..144), digest hand-over (80 -> 81).
            for j in 0..32 {
                tr.assert_zero(cact.clone() * (e(nx[XIN + j]) - xp[j].clone()));
                tr.assert_zero(cact.clone() * (e(nx[YIN + j]) - yp[j].clone()));
            }
            // Nine digest words hold seven nibbles each. Word eight has 27 significant bits.
            let end = pv(P_K);
            let ordinary = cact.clone() * (one.clone() - end.clone());
            let boundary = cact.clone() * end;
            let digit = (0..4).fold(AB::Expr::ZERO, |a, j| a + r(j) * k(1 << j));
            let head = e(lo[WORDS]);
            tr.assert_zero(
                ordinary.clone() * (head.clone() - digit.clone() - k(16) * e(nx[WORDS])),
            );
            tr.assert_zero(boundary.clone() * (head - digit));
            for j in 0..9 {
                // The digest bits still occupy physical positions 0..255 on row 80.
                let expected = (0..28)
                    .filter(|b| 28 * j + b < NR)
                    .fold(AB::Expr::ZERO, |a, b| a + e(lo[28 * j + b]) * k(1 << b));
                tr.assert_zero(at80.clone() * (e(nx[WORDS + j]) - expected));
                if j > 0 {
                    tr.assert_zero(ordinary.clone() * (e(nx[WORDS + j]) - e(lo[WORDS + j])));
                }
                let shifted = if j < 8 {
                    e(lo[WORDS + j + 1])
                } else {
                    AB::Expr::ZERO
                };
                tr.assert_zero(boundary.clone() * (e(nx[WORDS + j]) - shifted));
            }
            // SHA rounds.
            for (dst, src) in [(1, 0), (2, 1), (3, 2), (5, 4), (6, 5), (7, 6)] {
                for i in 0..64 {
                    tr.assert_zero((nbit(st(dst, i)) - bit(st(src, i))) * sact.clone());
                }
            }
            for kk in 0..15 {
                for d in 0..32 {
                    tr.assert_zero(
                        (schedule_digit(&nx, kk, d) - schedule_digit(&lo, kk + 1, d))
                            * sact.clone(),
                    );
                }
            }
            for l in 0..4 {
                let cin = |base: usize| {
                    if l == 0 {
                        AB::Expr::ZERO
                    } else {
                        c3(base, l - 1)
                    }
                };
                let t1 = limb(&wh, l)
                    + limb(&s1, l)
                    + limb(&ch, l)
                    + pv(P_K + l)
                    + schedule_limb(&lo, 0, l);
                let asum = t1.clone() + limb(&s0, l) + limb(&mj, l) + cin(SCA);
                tr.assert_zero((asum - limb(&na, l) - c3(SCA, l) * k(1 << 16)) * sact.clone());
                let esum = limb(&wd, l) + t1 + cin(SCE);
                tr.assert_zero((esum - limb(&ne, l) - c3(SCE, l) * k(1 << 16)) * sact.clone());
                let wsum = limb(&ss1, l)
                    + schedule_limb(&lo, 9, l)
                    + limb(&ss0, l)
                    + schedule_limb(&lo, 0, l)
                    + cin(SCW);
                tr.assert_zero(
                    (wsum - schedule_limb(&nx, 15, l) - c3(SCW, l) * k(1 << 16)) * sact.clone(),
                );
            }
        }
        {
            let mut first = builder.when_first_row();
            for w in 0..8 {
                for i in 0..64 {
                    first.assert_eq(lo[st(w, i)], k((self.iv[w] >> i) & 1));
                }
            }
            for kk in 4..16 {
                let v: u64 = if kk == 4 {
                    1 << 63
                } else if kk == 15 {
                    256
                } else {
                    0
                };
                for d in 0..32 {
                    first.assert_eq(schedule_digit(&lo, kk, d), k((v >> (2 * d)) & 3));
                }
            }
        }
        // Feed-forward at row 80: H_i = IV_i + state_i mod 2^64, H bits = R (RFC order) + SX.
        for wi in 0..4 {
            let hw: Vec<AB::Expr> = (0..64).map(|q| bit(hcol(wi, q))).collect();
            let sw = colword(st(wi, 0));
            for l in 0..4 {
                let cin = if l == 0 {
                    AB::Expr::ZERO
                } else {
                    bit(SHC + 4 * wi + l - 1)
                };
                let lhs = k((self.iv[wi] >> (16 * l)) & 0xffff) + limb(&sw, l) + cin;
                let rhs = limb(&hw, l) + bit(SHC + 4 * wi + l) * k(1 << 16);
                builder.assert_zero((lhs - rhs) * at80.clone());
            }
        }

        // ---- endpoint row 144 ----
        for i in 0..WORDS + 9 {
            builder.assert_zero(pend.clone() * e(lo[i]));
        }
        let xa = lam.clone();
        let kb = |j: usize| e(lo[KBITS + j]);
        for j in 0..32 {
            let lhs = xa[j].clone() + if j == 0 { k(19) } else { kb(j - 1) };
            let rhs = if j == 31 {
                xp[j].clone()
            } else {
                xp[j].clone() + kb(j) * k(256)
            };
            builder.assert_zero(pend.clone() * (lhs - rhs));
        }
        let y31 = (0..7).fold(AB::Expr::ZERO, |a, t| a + e(lo[Y31 + t]) * k(1 << t));
        let s = e(lo[SBIT]);
        builder.assert_zero(pend.clone() * (pis[31].into() - y31.clone() - s.clone() * k(128)));
        let parity_difference = e(lo[LAMB]) - s;
        builder.assert_zero(pend.clone() * parity_difference.clone() * (parity_difference - k(2)));
        let ypub: Vec<AB::Expr> = (0..32)
            .map(|j| if j == 31 { y31.clone() } else { pis[j].into() })
            .collect();
        let bx: Vec<AB::Expr> = (0..32).map(|j| x[j].clone() + k(self.beta[j])).collect();
        let kc: Vec<AB::Expr> = (0..32)
            .map(|j| k([0x08, 0x6d, 0x07].get(j).copied().unwrap_or(0)))
            .collect();
        let mut e1 = Vec::new();
        let mut e2 = Vec::new();
        for j in 0..32 {
            e1.push(conv(&ypub, &bx, j, AB::Expr::ZERO, k(38)) - x[j].clone() - kc[j].clone());
            e2.push(
                conv(&xa, &y, j, AB::Expr::ZERO, k(38)) + conv(&kc, &x, j, AB::Expr::ZERO, k(38)),
            );
        }
        for z in zero_rows(e1, 0) {
            builder.assert_zero(pend.clone() * z);
        }
        for z in zero_rows(e2, 1) {
            builder.assert_zero(pend.clone() * z);
        }
    }
}
fn sconv(a: &[u64; 32], b: &[u64; 32], j: usize) -> i128 {
    conv(
        &a.map(|v| v as i128),
        &b.map(|v| v as i128),
        j,
        0i128,
        38i128,
    )
}

fn carries(dv: &[i128; 32], p: &BigUint) -> [i128; 32] {
    let s = dv
        .iter()
        .rev()
        .fold(BigInt::from(0), |acc, &v| (acc << 8usize) + BigInt::from(v));
    let pi = BigInt::from_biguint(Sign::Plus, p.clone());
    assert!((&s % &pi) == BigInt::from(0), "congruence must hold");
    let c31: i128 = (&s / &pi).try_into().expect("small quotient");
    let mut c = [0i128; 32];
    let mut prev = 19 * c31;
    for j in 0..32 {
        let base = if j == 31 { 128 } else { 256 };
        let tot = dv[j] + prev;
        assert!(tot % base == 0);
        c[j] = tot / base;
        prev = c[j];
    }
    assert_eq!(c[31], c31);
    c
}

fn put_carries(row: &mut [Val], ch: usize, cs: &[i128; 32]) {
    for (j, &carry) in cs.iter().enumerate() {
        let slot = 32 * ch + j;
        let (start, end) = (CARRY_OFFSETS[slot], CARRY_OFFSETS[slot + 1]);
        let encoded = carry + i128::from(CARRY_BIASES[slot]);
        assert!((0..(1i128 << (2 * (end - start)))).contains(&encoded));
        for (t, col) in (start..end).enumerate() {
            row[CAR + col] = Val::from_u64(((encoded >> (2 * t)) & 3) as u64);
        }
    }
}

struct Built {
    rows: Vec<Vec<Val>>,
    pk: [u8; 32],
    scalar: BigUint,
}

fn matrix(rows: &[Vec<Val>], w: usize) -> RowMajorMatrix<Val> {
    RowMajorMatrix::new(rows.iter().flatten().copied().collect(), w)
}

fn build(
    c: &Ctx,
    tables: &[[(BigUint, BigUint); 8]],
    start: &(BigUint, BigUint),
    seed: &[u8; 32],
    kk: &[u64; 80],
    iv: &[u64; 8],
) -> Built {
    let p = &c.p;
    let mut rows = vec![vec![Val::ZERO; WIDTH]; ROWS];
    let setw = |row: &mut Vec<Val>, base: usize, v: u64| {
        for i in 0..64 {
            row[base + i] = Val::from_u64((v >> i) & 1);
        }
    };
    // SHA rows 0..80.
    let sh = sha512_block(seed, kk, iv);
    for t in 0..=80 {
        let row = &mut rows[t];
        for wi in 0..8 {
            setw(row, SA + 64 * wi, sh.states[t][wi]);
        }
        for wi in 0..16 {
            let v = sh.w[t + wi];
            let base = schedule_start(wi);
            if word_bits(wi) {
                setw(row, base, v);
            } else {
                for d in 0..32 {
                    row[base + d] = Val::from_u64((v >> (2 * d)) & 3);
                }
            }
        }
        if t < 80 {
            let [a, b, cc, d, ee, f, g, h] = sh.states[t];
            let s1 = ee.rotate_right(14) ^ ee.rotate_right(18) ^ ee.rotate_right(41);
            let chv = (ee & f) ^ (!ee & g);
            let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
            let mj = (a & b) ^ (a & cc) ^ (b & cc);
            let (ca, na) = limb_carries(&[h, s1, chv, kk[t], sh.w[t], s0, mj]);
            let (ce, ne) = limb_carries(&[d, h, s1, chv, kk[t], sh.w[t]]);
            let wt = &sh.w[t..t + 16];
            let ss0 = wt[1].rotate_right(1) ^ wt[1].rotate_right(8) ^ (wt[1] >> 7);
            let ss1 = wt[14].rotate_right(19) ^ wt[14].rotate_right(61) ^ (wt[14] >> 6);
            let (cw, nw) = limb_carries(&[ss1, wt[9], ss0, wt[0]]);
            assert!(na == sh.states[t + 1][0] && ne == sh.states[t + 1][4] && nw == sh.w[t + 16]);
            for l in 0..4 {
                for bb in 0..3 {
                    row[SCA + 3 * l + bb] = Val::from_u64((ca[l] >> bb) & 1);
                    row[SCE + 3 * l + bb] = Val::from_u64((ce[l] >> bb) & 1);
                    row[SCW + 3 * l + bb] = Val::from_u64((cw[l] >> bb) & 1);
                }
            }
        } else {
            for wi in 0..4 {
                let (cf, hv) = limb_carries(&[iv[wi], sh.states[80][wi]]);
                assert_eq!(hv, sh.digest[wi]);
                for l in 0..4 {
                    row[SHC + 4 * wi + l] = Val::from_u64(cf[l]);
                }
            }
        }
    }
    let mut db = [0u8; 32];
    for i in 0..4 {
        db[8 * i..8 * i + 8].copy_from_slice(&sh.digest[i].to_be_bytes());
    }
    let dbit = |kbit: usize| ((db[kbit / 8] >> (kbit % 8)) & 1) as u64;
    for kbit in 3..=253 {
        rows[80][R0 + kbit - 3] = Val::from_u64(dbit(kbit));
    }
    for (ix, kbit) in [0usize, 1, 2, 254, 255].iter().enumerate() {
        rows[80][SX + ix] = Val::from_u64(dbit(*kbit));
    }
    let mut scalar = BigUint::from_bytes_le(&db);
    for b in [0u64, 1, 2, 255] {
        scalar.set_bit(b, false);
    }
    scalar.set_bit(254, true);
    // Curve rows 81..143.
    let alpha = bytes(&c.alpha);
    let (mut x, mut y) = start.clone();
    let mut reg: Vec<u64> = (0..NR)
        .map(|i| if scalar.bit((3 + i) as u64) { 1 } else { 0 })
        .collect();
    for (t, (_s, w)) in windows().into_iter().enumerate() {
        let d: Vec<u64> = (0..4).map(|j| reg[j]).collect();
        let top = if w == 4 { d[3] } else { d[2] };
        let i0 = 1 - (d[0] ^ top);
        let i1 = 1 - (d[1] ^ top);
        let i2 = if w == 4 { 1 - (d[2] ^ top) } else { 0 };
        let idx = (i0 + 2 * i1 + 4 * i2) as usize;
        let (uq, qy) = &tables[t][idx];
        let nn = if top == 1 { (p - qy) % p } else { qy.clone() };
        let v = (p - &nn) % p;
        let lam = (&v + p - &y) % p * inv(&((uq + p - &x) % p), p) % p;
        let x1 = (&lam * &lam + 3u8 * p - &c.alpha - &x - uq) % p;
        let y1 = (&lam * ((&x + p - &x1) % p) + p - &y) % p;
        let (xb, yb, ub, lb, x1b, y1b) = (
            bytes(&x),
            bytes(&y),
            bytes(uq),
            bytes(&lam),
            bytes(&x1),
            bytes(&y1),
        );
        let qb = bytes(qy);
        // Signed digits of the selected ordinate: QY, or p - QY digit-wise when top = 1.
        let nb: [i64; 32] = core::array::from_fn(|j| {
            if top == 1 {
                PB[j] as i64 - qb[j] as i64
            } else {
                qb[j] as i64
            }
        });
        assert!(
            nb.iter()
                .rev()
                .fold(BigInt::from(0), |a, &v| (a << 8usize) + v)
                == BigInt::from_biguint(Sign::Plus, nn.clone())
                || nn == BigUint::from(0u8)
        );
        let mut dv = [[0i128; 32]; 3];
        for j in 0..32 {
            let lx = sconv(&lb, &xb, j);
            dv[0][j] = sconv(&lb, &ub, j) - lx + yb[j] as i128 + nb[j] as i128;
            dv[1][j] = sconv(&lb, &lb, j)
                - xb[j] as i128
                - x1b[j] as i128
                - ub[j] as i128
                - alpha[j] as i128;
            dv[2][j] = sconv(&lb, &x1b, j) - lx + yb[j] as i128 + y1b[j] as i128;
        }
        let row = &mut rows[CURVE0 + t];
        for j in 0..32 {
            row[XIN + j] = Val::from_u64(xb[j]);
            row[YIN + j] = Val::from_u64(yb[j]);
            row[USEL + j] = Val::from_u64(ub[j]);
            row[NSEL + j] = if nb[j] >= 0 {
                Val::from_u64(nb[j] as u64)
            } else {
                -Val::from_u64((-nb[j]) as u64)
            };
            for d in 0..4 {
                for (col, value) in [(LAMB, lb[j]), (XPB, x1b[j]), (YPB, y1b[j])] {
                    row[col + 4 * j + d] = Val::from_u64((value >> (2 * d)) & 3);
                }
            }
        }
        for ch in 0..3 {
            put_carries(row, ch, &carries(&dv[ch], p));
        }
        for i in 0..4 {
            row[i] = Val::from_u64(reg[i]);
        }
        for j in 0..9 {
            let group = t / 7 + j;
            if group < 9 {
                let mut value = 0u64;
                for b in 0..28 {
                    let i = 28 * group + b;
                    if i < NR && scalar.bit((3 + i) as u64) {
                        value |= 1 << b;
                    }
                }
                if j == 0 {
                    value >>= 4 * (t % 7);
                }
                row[WORDS + j] = Val::from_u64(value);
            }
        }
        row[TOP] = Val::from_u64(top);
        row[I0] = Val::from_u64(i0);
        row[I0 + 1] = Val::from_u64(i1);
        row[I0 + 2] = Val::from_u64(i2);
        row[OH + idx] = Val::ONE;
        reg = (0..NR)
            .map(|i| if i + w < NR { reg[i + w] } else { 0 })
            .collect();
        x = x1;
        y = y1;
    }
    // Endpoint row.
    let ya = (&x + p - &c.beta) % p * inv(&((&c.beta + &x) % p), p) % p;
    let xa = &c.beta * &x % p * inv(&y, p) % p;
    let sign = if xa.bit(0) { 1u64 } else { 0 };
    let enc = &ya | (BigUint::from(sign) << 255usize);
    let mut pk = [0u8; 32];
    for (i, b) in enc.to_bytes_le().iter().enumerate() {
        pk[i] = *b;
    }
    let (xb, yb, xab, yab) = (bytes(&x), bytes(&y), bytes(&xa), bytes(&ya));
    let zb = bytes(&(&xa + 19u8));
    let beta = bytes(&c.beta);
    let kc: [u64; 32] =
        core::array::from_fn(|j| [0x08u64, 0x6d, 0x07].get(j).copied().unwrap_or(0));
    let bx: [u64; 32] = core::array::from_fn(|j| xb[j] + beta[j]);
    let mut e1 = [0i128; 32];
    let mut e2 = [0i128; 32];
    for j in 0..32 {
        e1[j] = sconv(&yab, &bx, j) - xb[j] as i128 - kc[j] as i128;
        e2[j] = sconv(&xab, &yb, j) + sconv(&kc, &xb, j);
    }
    let row = &mut rows[ENDROW];
    for j in 0..32 {
        row[XIN + j] = Val::from_u64(xb[j]);
        row[YIN + j] = Val::from_u64(yb[j]);
        for d in 0..4 {
            row[LAMB + 4 * j + d] = Val::from_u64((xab[j] >> (2 * d)) & 3);
            row[XPB + 4 * j + d] = Val::from_u64((zb[j] >> (2 * d)) & 3);
        }
    }
    let mut carry = 19u64;
    for j in 0..31 {
        let tot = xab[j] + carry;
        carry = tot >> 8;
        row[KBITS + j] = Val::from_u64(carry);
    }
    for t in 0..7 {
        row[Y31 + t] = Val::from_u64((yab[31] >> t) & 1);
    }
    row[SBIT] = Val::from_u64(sign);
    put_carries(row, 0, &carries(&e1, p));
    put_carries(row, 1, &carries(&e2, p));
    Built { rows, pk, scalar }
}
/// SHA-512 constants from first principles: fractional parts of cube / square roots of primes.
fn sha_consts() -> ([u64; 80], [u64; 8]) {
    let mut primes = Vec::new();
    let mut n = 2u64;
    while primes.len() < 80 {
        if (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0) {
            primes.push(n);
        }
        n += 1;
    }
    let low64 = |v: BigUint| -> u64 { (v & BigUint::from(u64::MAX)).try_into().unwrap() };
    let kk: [u64; 80] =
        core::array::from_fn(|i| low64((BigUint::from(primes[i]) << 192usize).cbrt()));
    let iv: [u64; 8] =
        core::array::from_fn(|i| low64((BigUint::from(primes[i]) << 128usize).sqrt()));
    assert_eq!(iv[0], 0x6a09e667f3bcc908);
    assert_eq!(kk[0], 0x428a2f98d728ae22);
    (kk, iv)
}

struct ShaTrace {
    states: Vec<[u64; 8]>,
    w: Vec<u64>,
    digest: [u64; 8],
}

fn sha512_block(seed: &[u8; 32], kk: &[u64; 80], iv: &[u64; 8]) -> ShaTrace {
    let mut w = vec![0u64; 96];
    for i in 0..4 {
        w[i] = u64::from_be_bytes(seed[8 * i..8 * i + 8].try_into().unwrap());
    }
    w[4] = 1 << 63;
    w[15] = 256;
    for t in 16..96 {
        let s0 = w[t - 15].rotate_right(1) ^ w[t - 15].rotate_right(8) ^ (w[t - 15] >> 7);
        let s1 = w[t - 2].rotate_right(19) ^ w[t - 2].rotate_right(61) ^ (w[t - 2] >> 6);
        w[t] = s1
            .wrapping_add(w[t - 7])
            .wrapping_add(s0)
            .wrapping_add(w[t - 16]);
    }
    let mut s = *iv;
    let mut states = vec![s];
    for t in 0..80 {
        let [a, b, c, d, e, f, g, h] = s;
        let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let ch = (e & f) ^ (!e & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(kk[t])
            .wrapping_add(w[t]);
        let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
        let mj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(mj);
        s = [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g];
        states.push(s);
    }
    let digest: [u64; 8] = core::array::from_fn(|i| iv[i].wrapping_add(s[i]));
    ShaTrace { states, w, digest }
}

/// Limb carries (16-bit limbs) for a sum of 64-bit terms; returns (carries, result).
fn limb_carries(terms: &[u64]) -> ([u64; 4], u64) {
    let mut c = [0u64; 4];
    let mut cin = 0u64;
    let mut out = 0u64;
    for l in 0..4 {
        let s: u64 = terms.iter().map(|t| (t >> (16 * l)) & 0xffff).sum::<u64>() + cin;
        out |= (s & 0xffff) << (16 * l);
        c[l] = s >> 16;
        cin = c[l];
    }
    (c, out)
}

/// Synthetic public request.
struct Intent {
    relation: Vec<u8>,
    chain: [u8; 32],
    program: [u8; 32],
    old_key: [u8; 32],
    nonce: u64,
    expires_at_slot: u64,
    suite: u16,
    destination: Vec<u8>,
}
impl Intent {
    fn encode(&self) -> Vec<u8> {
        let mut out = b"Zastava/Ed25519-PoKoS/migrate/v1\0".to_vec();
        out.extend((self.relation.len() as u16).to_le_bytes());
        out.extend(&self.relation);
        out.extend(self.chain);
        out.extend(self.program);
        out.extend(self.old_key);
        out.extend(self.nonce.to_le_bytes());
        out.extend(self.expires_at_slot.to_le_bytes());
        out.extend(self.suite.to_le_bytes());
        out.extend((self.destination.len() as u32).to_le_bytes());
        out.extend(&self.destination);
        out
    }
    fn transcript_init(&self) -> Vec<u8> {
        let suite = b"Zastava/rfc8032/q144/";
        let mut bytes = suite.to_vec();
        bytes.extend_from_slice(ARM.as_bytes());
        bytes.push(0);
        bytes.extend(self.encode());
        wide_initial(&bytes).to_vec()
    }
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.0
}

const RFC: [(&str, &str, &str); 5] = [
    (
        "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
        "4fe94d9006f020a5a3c080d96827fffd3c010ac0f12e7a42cb33284f86837c30",
        "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
    ),
    (
        "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
        "512e502eb0249a255e1c827f3b6b6c7f0a79f4ca8575a91528d58258d79ebd68",
        "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
    ),
    (
        "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
        "5ca91e9981a125131bf5c2c54e7f4dba113dc2155ba523908402d95e758b9a90",
        "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
    ),
    (
        "f5e5767cf153319517630f226876b86c8160cc583bc013744c6bf255f5cc0ee5",
        "48cc88f44f786eb86a0e26829ca4b304aa44b27ff2de6e4bd386f80e8d889c60",
        "278117fc144c72340f67d0f2316e8386ceffbf2b2428c9c51fef7c597f1d426e",
    ),
    (
        "833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42",
        "45b64172c7528f1af4a5a85dd6dbd87292a0079bf113570bec4be0594fcedd30",
        "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf",
    ),
];

fn hex32(s: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

fn main() {
    let arg = std::env::args().nth(1).expect("supply rfc1 through rfc5");
    let c = Ctx::new();

    let (kk, iv) = sha_consts();
    let tables: Vec<[(BigUint, BigUint); 8]> = windows()
        .into_iter()
        .map(|(s, w)| {
            let base = c.pw[s - 1].clone();
            let two = c.add(&base, &base);
            let mut pts = vec![base.clone()];
            for _ in 1..(1usize << (w - 1)) {
                let q = c.add(pts.last().unwrap(), &two);
                pts.push(q);
            }
            let ent: Vec<(BigUint, BigUint)> =
                (0..8).map(|e| c.wpoint(&pts[e % pts.len()])).collect();
            core::array::from_fn(|e| ent[e].clone())
        })
        .collect();
    let mut prep = vec![Val::ZERO; ROWS * PW];
    for t in 0..ROWS {
        let row = &mut prep[t * PW..(t + 1) * PW];
        if (CURVE0..ENDROW).contains(&t) {
            for en in 0..8 {
                let (uq, qy) = &tables[t - CURVE0][en];
                let (ub, qb) = (bytes(uq), bytes(qy));
                for j in 0..32 {
                    row[64 * en + j] = Val::from_u64(ub[j]);
                    row[64 * en + 32 + j] = Val::from_u64(qb[j]);
                }
            }
            row[P_CACT] = Val::ONE;
        }
        if t == ENDROW - 1 {
            row[P_SIG] = Val::ONE;
        }
        if (CURVE0..ENDROW).contains(&t) && (t - CURVE0) % 7 == 6 {
            row[P_K] = Val::ONE;
        }
        if t == CURVE0 {
            row[P_CFIRST] = Val::ONE;
        }
        if t < 80 {
            row[P_SACT] = Val::ONE;
            for l in 0..4 {
                row[P_K + l] = Val::from_u64((kk[t] >> (16 * l)) & 0xffff);
            }
        }
        if t == 80 {
            row[P_AT80] = Val::ONE;
        }
        if t == ENDROW {
            row[P_END] = Val::ONE;
        }
    }
    let k0 = (BigUint::from(1u8) << 254usize) + (BigUint::from(1u8) << 253usize) - 4u8;
    let o = c.mul(&k0);
    let start = c.wpoint(&o); // basis P: accumulator [k0]B in G, no T2
    let air = StackAir {
        prep: RowMajorMatrix::new(prep, PW),
        alpha: bytes(&c.alpha),
        beta: bytes(&c.beta),
        start: (bytes(&start.0), bytes(&start.1)),
        iv,
    };
    let degree = get_max_constraint_degree::<Val, _>(&air, AirLayout::from_air(&air), ROWS);
    if arg == "--verify" {
        let bytes = std::fs::read("public.bin").expect("public.bin");
        let pk: [u8; 32] = bytes[..].try_into().unwrap();
        let pis = public_values(&pk).expect("canonical RFC public key");
        let intent = Intent {
            relation: b"rfc8032-seed-to-key/v1".to_vec(),
            chain: [17; 32],
            program: [18; 32],
            old_key: pk,
            nonce: 7,
            expires_at_slot: 12000,
            suite: 65535,
            destination: vec![19; 64],
        };
        let init = intent.transcript_init();
        const VK_SEED: u64 = 0x4f50_5553_7076_6b31;
        let suite = |fixed| {
            config(
                &init,
                fixed,
                Profile {
                    log_rate: 4,
                    queries: 144,
                    grind: 0,
                },
            )
        };

        let (_, vk) = setup_preprocessed(&suite(Some(VK_SEED)), &air, DEGREE_BITS)
            .expect("setup")
            .expect("preprocessed table");
        let config = suite(None);
        let wire = std::fs::read("proof.bin").expect("proof.bin");
        let proof: p3_uni_stark::Proof<Config> = bincode::deserialize(&wire).expect("decode");
        assert_eq!(bincode::serialize(&proof).unwrap(), wire);
        assert!(verify_with_preprocessed(&config, &air, &proof, &pis, Some(&vk)).is_ok());
        let mut changed = pis;
        changed[0] = Val::from_u64((bytes[0] ^ 1) as u64);
        assert!(verify_with_preprocessed(&config, &air, &proof, &changed, Some(&vk)).is_err());
        println!("verified public inputs and rejected changed key");
        return;
    }

    let index = arg
        .strip_prefix("rfc")
        .expect("expected RFC fixture")
        .parse::<usize>()
        .unwrap();
    assert!((1..=5).contains(&index));
    let (seed_hex, scalar_hex, pk_hex) = RFC[index - 1];
    let seed = hex32(seed_hex);
    let pk = hex32(pk_hex);
    let pis = public_values(&pk).expect("canonical RFC public key");

    let t = Instant::now();
    let built = build(&c, &tables, &start, &seed, &kk, &iv);
    let trace = matrix(&built.rows, WIDTH);
    let witness_ms = ms(t);

    let (x, y) = c.mul(&built.scalar);
    let encoded = y | ((x & BigUint::from(1u8)) << 255usize);
    let native_ok = BigUint::from_bytes_le(&pk) == encoded;
    let fixture_ok =
        built.pk == pk && built.scalar == BigUint::parse_bytes(scalar_hex.as_bytes(), 16).unwrap();
    assert!(native_ok && fixture_ok);

    let intent = Intent {
        relation: b"rfc8032-seed-to-key/v1".to_vec(),
        chain: [17; 32],
        program: [18; 32],
        old_key: pk,
        nonce: 7,
        expires_at_slot: 12000,
        suite: 65535,
        destination: vec![19; 64],
    };
    let init = intent.transcript_init();
    const VK_SEED: u64 = 0x4f50_5553_7076_6b31;
    let suite = |fixed| {
        config(
            &init,
            fixed,
            Profile {
                log_rate: 4,
                queries: 144,
                grind: 0,
            },
        )
    };
    let t = Instant::now();
    let (pdata, vk) = setup_preprocessed(&suite(Some(VK_SEED)), &air, DEGREE_BITS)
        .expect("setup")
        .expect("preprocessed table");
    let setup_ms = ms(t);
    let prover = suite(None);
    let t = Instant::now();
    let proof = prove_with_preprocessed(&prover, &air, trace, &pis, Some(&pdata)).expect("prove");
    let prove_ms = ms(t);
    let t = Instant::now();
    let wire = bincode::serialize(&proof).unwrap();
    let encode_ms = ms(t);
    {
        let path = "proof.bin";
        std::fs::write(path, &wire).expect("save randomized proof");
    }
    let t = Instant::now();
    let decoded: p3_uni_stark::Proof<Config> = bincode::deserialize(&wire).unwrap();
    let decode_ms = ms(t);

    let (_, expected) = setup_preprocessed(&suite(Some(VK_SEED)), &air, DEGREE_BITS)
        .expect("public setup")
        .expect("public table");
    let vk_bytes = bincode::serialize(&vk.commitment).unwrap();
    let vk_recomputed = bincode::serialize(&expected.commitment).unwrap() == vk_bytes;
    assert!(vk_recomputed);
    let verifier = suite(None);
    let t = Instant::now();
    let verified =
        verify_with_preprocessed(&verifier, &air, &decoded, &pis, Some(&expected)).is_ok();
    let verify_ms = ms(t);
    let rejects = |bytes: [u8; 32]| {
        let values = public_values(&bytes).expect("changed key is canonical");
        verify_with_preprocessed(&verifier, &air, &decoded, &values, Some(&expected)).is_err()
    };
    let mut sign = pk;
    sign[31] ^= 0x80;
    let mut y = pk;
    y[0] ^= 1;
    let other = hex32(RFC[index % 5].2);
    let rejections = [
        ("y_bit0_flip", rejects(y)),
        ("sign_flip", rejects(sign)),
        ("other_rfc_key", rejects(other)),
    ];
    let all = rejections.iter().all(|(_, ok)| *ok);
    assert!(verified && all);
    let tag = |bytes: &[u8]| -> String {
        sha512_parts(&[bytes])
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    };
    let rejections: std::collections::BTreeMap<_, _> = rejections.into_iter().collect();
    println!(
        "{}",
        serde_json::json!({
            "arm":ARM, "input":arg, "pk_hex":pk_hex, "fixture_matches":fixture_ok,
            "public_values":pis.len(), "native_key_matches":native_ok, "rows":ROWS, "width":WIDTH,
            "preprocessed_width":PW, "max_constraint_degree":degree, "log_blowup":4,
            "num_queries":144, "log_final_poly_len":0, "max_log_arity":1, "commit_pow_bits":0,
            "query_pow_bits":0, "random_codewords":8, "quotient_chunks":decoded.opened_values.quotient_chunks.len(),
            "vk_recomputed":vk_recomputed, "vk_commitment_sha512":tag(&vk_bytes),
            "witness_ms":witness_ms, "setup_ms":setup_ms, "prove_ms":prove_ms,
            "encode_ms":encode_ms, "decode_ms":decode_ms, "verify_ms":verify_ms,
            "proof_bytes_bincode":wire.len(), "honest_verified":verified,
            "rejections":rejections, "all_rejected":all
        })
    );
}

fn public_values(pk: &[u8; 32]) -> Option<Vec<Val>> {
    let sign = pk[31] >> 7;
    let mut y_bytes = *pk;
    y_bytes[31] &= 0x7f;
    let y = BigUint::from_bytes_le(&y_bytes);
    let p = (BigUint::from(1u8) << 255usize) - 19u8;
    if y >= p || (sign != 0 && (y == BigUint::from(1u8) || y == p - 1u8)) {
        return None;
    }
    Some(pk.iter().map(|&b| Val::from_u64(u64::from(b))).collect())
}
