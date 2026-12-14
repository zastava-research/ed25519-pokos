use num_bigint::{BigInt, BigUint, Sign};
use p3_air::symbolic::AirLayout;
use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_fri::{FriParameters, HidingFriPcs};
use p3_koala_bear::KoalaBear;
use p3_matrix::dense::RowMajorMatrix;
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_security::{fri::FriRegime, grinding::GrindingSites};
use p3_uni_stark::{
    OpeningShape, StarkConfig, StarkGenericConfig, StarkSecurityParams, prove_with_preprocessed,
    setup_preprocessed, verify_with_preprocessed,
};
use rand::{SeedableRng, rngs::StdRng};
use sha2::Digest;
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
const ROWS: usize = 256;
const R0: usize = 0; // shift register; digest bits a_3..a_253 at row 80
const NR: usize = 251;
const SX: usize = 251; // digest bits 0, 1, 2, 254, 255 (row 80)
const XIN: usize = 256;
const YIN: usize = 288;
const TOP: usize = 320;
const I0: usize = 321;
const OH: usize = 324;
const USEL: usize = 332;
const NSEL: usize = 364;
const LAMB: usize = 396;
const XPB: usize = LAMB + 256;
const YPB: usize = XPB + 255;
const CAR: usize = YPB + 256;
const CBITS: usize = 11; // base-4 pieces per signed carry
const WIDTH: usize = CAR + 3 * 32 * CBITS;
// SHA overlay on [LAMB, SHA_END) in rows 0..80 (all bit columns).
const SA: usize = LAMB;
const SW: usize = SA + 512;
const SCW: usize = SW + 1024;
const SCA: usize = SCW + 12;
const SCE: usize = SCA + 12;
const SHC: usize = SCE + 12;
const SHA_END: usize = SHC + 16;
const _: () = assert!(SHA_END <= WIDTH);
const BIAS: u64 = 1 << 20;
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

fn b7(j: usize) -> usize {
    if j == 31 { 7 } else { 8 }
}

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
    accounts: usize,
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
        32 * self.accounts
    }
    fn preprocessed_width(&self) -> usize {
        PW + 1 + self.accounts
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

        // Ungated ranges: every row stores bits / base-4 pieces in these columns.
        for col in (0..XIN).chain(TOP..USEL).chain(LAMB..CAR) {
            builder.assert_bool(lo[col]);
        }
        for col in CAR..WIDTH {
            let v = e(lo[col]);
            builder.assert_zero(
                v.clone() * (v.clone() - one.clone()) * (v.clone() - k(2)) * (v - k(3)),
            );
        }
        // SHA bits overlaid on the carry region: boolean in rows 0..80.
        for col in CAR..SHA_END {
            builder.assert_zero(
                (sact.clone() + at80.clone()) * e(lo[col]) * (e(lo[col]) - one.clone()),
            );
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
        let digits = |base: usize, j: usize, nb: usize| {
            (0..nb).fold(AB::Expr::ZERO, |a, t| {
                a + e(lo[base + 8 * j + t]) * k(1 << t)
            })
        };
        let lam: Vec<AB::Expr> = (0..32).map(|j| digits(LAMB, j, 8)).collect();
        let xp: Vec<AB::Expr> = (0..32).map(|j| digits(XPB, j, b7(j))).collect();
        let yp: Vec<AB::Expr> = (0..32).map(|j| digits(YPB, j, 8)).collect();
        let x: Vec<AB::Expr> = (0..32).map(|j| e(lo[XIN + j])).collect();
        let y: Vec<AB::Expr> = (0..32).map(|j| e(lo[YIN + j])).collect();
        let u: Vec<AB::Expr> = (0..32).map(|j| e(lo[USEL + j])).collect();
        let n: Vec<AB::Expr> = (0..32).map(|j| e(lo[NSEL + j])).collect();
        let carry = |ch: usize, j: usize| {
            (0..CBITS).fold(AB::Expr::ZERO, |a, t| {
                a + e(lo[CAR + (ch * 32 + j) * CBITS + t]) * k(1 << (2 * t))
            }) - k(BIAS)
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
        let ww = |kk: usize, i: usize| SW + 64 * kk + i;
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
        let (w0, w9) = (colword(ww(0, 0)), colword(ww(9, 0)));
        let (na, ne, nw15) = (ncolword(st(0, 0)), ncolword(st(4, 0)), ncolword(ww(15, 0)));
        {
            let mut tr = builder.when_transition();
            // Curve transitions (rows 81..143 -> 82..144), digest hand-over (80 -> 81).
            for j in 0..32 {
                tr.assert_zero(cact.clone() * (e(nx[XIN + j]) - xp[j].clone()));
                tr.assert_zero(cact.clone() * (e(nx[YIN + j]) - yp[j].clone()));
            }
            for i in 0..NR {
                let s4 = if i + 4 < NR { r(i + 4) } else { AB::Expr::ZERO };
                let s3 = if i + 3 < NR { r(i + 3) } else { AB::Expr::ZERO };
                let shifted = (one.clone() - sigma.clone()) * s4 + sigma.clone() * s3;
                tr.assert_zero(cact.clone() * (e(nx[R0 + i]) - shifted));
                tr.assert_zero(at80.clone() * (e(nx[R0 + i]) - r(i)));
            }
            // SHA rounds.
            for (dst, src) in [(1, 0), (2, 1), (3, 2), (5, 4), (6, 5), (7, 6)] {
                for i in 0..64 {
                    tr.assert_zero((nbit(st(dst, i)) - bit(st(src, i))) * sact.clone());
                }
            }
            for kk in 0..15 {
                for i in 0..64 {
                    tr.assert_zero((nbit(ww(kk, i)) - bit(ww(kk + 1, i))) * sact.clone());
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
                let t1 = limb(&wh, l) + limb(&s1, l) + limb(&ch, l) + pv(P_K + l) + limb(&w0, l);
                let asum = t1.clone() + limb(&s0, l) + limb(&mj, l) + cin(SCA);
                tr.assert_zero((asum - limb(&na, l) - c3(SCA, l) * k(1 << 16)) * sact.clone());
                let esum = limb(&wd, l) + t1 + cin(SCE);
                tr.assert_zero((esum - limb(&ne, l) - c3(SCE, l) * k(1 << 16)) * sact.clone());
                let wsum = limb(&ss1, l) + limb(&w9, l) + limb(&ss0, l) + limb(&w0, l) + cin(SCW);
                tr.assert_zero((wsum - limb(&nw15, l) - c3(SCW, l) * k(1 << 16)) * sact.clone());
            }
        }
        {
            let mut first = builder.when(pv(PW));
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
                for i in 0..64 {
                    first.assert_eq(lo[ww(kk, i)], k((v >> i) & 1));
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
        for i in 0..NR {
            builder.assert_zero(pend.clone() * r(i));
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
        // The VK sets exactly one ordered account selector at each endpoint.
        let public_byte = |j: usize| {
            (0..self.accounts).fold(AB::Expr::ZERO, |sum, i| {
                let b: AB::Expr = pis[32 * i + j].into();
                sum + pv(PW + 1 + i) * b
            })
        };
        let y31 = (0..7).fold(AB::Expr::ZERO, |a, t| a + e(lo[Y31 + t]) * k(1 << t));
        let s = e(lo[SBIT]);
        builder.assert_zero(pend.clone() * (public_byte(31) - y31.clone() - s.clone() * k(128)));
        builder.assert_zero(pend.clone() * (e(lo[LAMB]) - s));
        let ypub: Vec<AB::Expr> = (0..32)
            .map(|j| if j == 31 { y31.clone() } else { public_byte(j) })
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

fn carries(dv: &[i128; 32], p: &BigUint) -> [u64; 32] {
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
    c.map(|v| {
        let b = v + BIAS as i128;
        assert!((0..(1i128 << (2 * CBITS))).contains(&b));
        b as u64
    })
}

fn put_carries(row: &mut [Val], ch: usize, cs: &[u64; 32]) {
    for j in 0..32 {
        for b in 0..CBITS {
            row[CAR + (ch * 32 + j) * CBITS + b] = Val::from_u64((cs[j] >> (2 * b)) & 3);
        }
    }
}

struct Built {
    rows: Vec<Vec<Val>>,
    pk: [u8; 32],
    scalar: BigUint,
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
        for kx in 0..16 {
            setw(row, SW + 64 * kx, sh.w[t + kx]);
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
            for bb in 0..8 {
                row[LAMB + 8 * j + bb] = Val::from_u64((lb[j] >> bb) & 1);
                row[YPB + 8 * j + bb] = Val::from_u64((y1b[j] >> bb) & 1);
            }
            for bb in 0..b7(j) {
                row[XPB + 8 * j + bb] = Val::from_u64((x1b[j] >> bb) & 1);
            }
        }
        for ch in 0..3 {
            put_carries(row, ch, &carries(&dv[ch], p));
        }
        for i in 0..NR {
            row[R0 + i] = Val::from_u64(reg[i]);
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
        for bb in 0..8 {
            row[LAMB + 8 * j + bb] = Val::from_u64((xab[j] >> bb) & 1);
        }
        for bb in 0..b7(j) {
            row[XPB + 8 * j + bb] = Val::from_u64((zb[j] >> bb) & 1);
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

fn canonical_key(key: &[u8; 32]) -> bool {
    let mut y = *key;
    y[31] &= 127;
    let mut p = [255; 32];
    p[0] = 237;
    p[31] = 127;
    y.iter().rev().cmp(p.iter().rev()).is_lt()
}

// The ordered keys, destinations and nonces are encoded with fixed record sizes.
fn batch_intent(keys: &[[u8; 32]], suite: &str, epoch: u64) -> Vec<u8> {
    let mut b = b"Zastava/p3-joint/intent/v1\0".to_vec();
    b.extend((suite.len() as u32).to_le_bytes());
    b.extend(suite.bytes());
    b.extend([17u8; 32]);
    b.extend([18u8; 32]);
    b.extend(epoch.to_le_bytes());
    b.extend((keys.len() as u32).to_le_bytes());
    for (i, key) in keys.iter().enumerate() {
        b.extend(*key);
        b.extend((7 + i as u64).to_le_bytes());
        b.extend(12000u64.to_le_bytes());
        b.extend(0x8002u16.to_le_bytes());
        let dest_hash = sha2::Sha256::digest(
            [
                b"Zastava/test-destination/".as_slice(),
                &(i as u32).to_le_bytes(),
            ]
            .concat(),
        );
        b.extend(dest_hash);
    }
    b
}
/// Count the verifier's out-of-domain constraint arithmetic from the symbolic DAG
/// (shared Arc nodes counted once): products of two non-constant operands (extension x
/// extension at the OOD point), products with a constant, and additions/subtractions/negations.
fn symbolic_counts(air: &StackAir) -> (usize, usize, usize, usize, usize) {
    use p3_air::symbolic::{BaseLeaf, SymbolicExpr, SymbolicExpression};
    use std::collections::HashSet;
    let cons: Vec<SymbolicExpression<Val>> =
        p3_uni_stark::get_symbolic_constraints(air, AirLayout::from_air(air));
    let mut seen: HashSet<*const SymbolicExpression<Val>> = HashSet::new();
    let (mut mul_ee, mut mul_c, mut addsub) = (0usize, 0usize, 0usize);
    let is_const =
        |e: &SymbolicExpression<Val>| matches!(e, SymbolicExpr::Leaf(BaseLeaf::Constant(_)));
    fn walk(
        e: &SymbolicExpression<Val>,
        seen: &mut HashSet<*const SymbolicExpression<Val>>,
        f: &mut dyn FnMut(&SymbolicExpression<Val>),
    ) {
        f(e);
        match e {
            SymbolicExpr::Add { x, y, .. }
            | SymbolicExpr::Sub { x, y, .. }
            | SymbolicExpr::Mul { x, y, .. } => {
                for c in [x, y] {
                    if seen.insert(std::sync::Arc::as_ptr(c)) {
                        walk(c, seen, f);
                    }
                }
            }
            SymbolicExpr::Neg { x, .. } => {
                if seen.insert(std::sync::Arc::as_ptr(x)) {
                    walk(x, seen, f);
                }
            }
            SymbolicExpr::Leaf(_) => {}
        }
    }
    let mut leaves = 0usize;
    for c in &cons {
        walk(c, &mut seen, &mut |e| match e {
            SymbolicExpr::Mul { x, y, .. } => {
                if is_const(x) || is_const(y) {
                    mul_c += 1
                } else {
                    mul_ee += 1
                }
            }
            SymbolicExpr::Add { .. } | SymbolicExpr::Sub { .. } | SymbolicExpr::Neg { .. } => {
                addsub += 1
            }
            SymbolicExpr::Leaf(_) => leaves += 1,
        });
    }
    (cons.len(), mul_ee, mul_c, addsub, leaves)
}

const ARM: &str = "signed";
// Historical signed and unsigned comparison.
fn encoded_key(key: &[u8; 32]) -> String {
    key.iter().map(|b| format!("{b:02x}")).collect()
}

fn checked_proof(data: &[u8]) -> Option<p3_uni_stark::Proof<Config>> {
    use bincode::Options;
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(10_000_000)
        .reject_trailing_bytes()
        .deserialize(data)
        .ok()
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let mode = args[1].as_str();
    let count = 1;
    let suite = "r16q144g0";
    let profile = Profile {
        log_rate: 4,
        queries: 144,
        grind: 0,
    };
    let epoch = args[2].parse::<u64>().unwrap();
    assert!(
        args[3].len() == 64 && args[3].bytes().all(|c| c.is_ascii_hexdigit()),
        "expected exactly 32 hexadecimal key bytes"
    );
    let key = hex32(&args[3]);
    let packet = &args[4];
    let begin = Instant::now();
    let stride = ENDROW + 1;
    let height = (count * stride)
        .max(2 * (profile.queries + 16))
        .next_power_of_two();
    let public_width = PW + 1 + count;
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
    let mut prep = vec![Val::ZERO; height * public_width];
    for pos in 0..count * stride {
        let account = pos / stride;
        let t = pos % stride;
        let row = &mut prep[pos * public_width..(pos + 1) * public_width];
        if t == 0 {
            row[PW] = Val::ONE;
        }
        if t == ENDROW {
            row[PW + 1 + account] = Val::ONE;
        }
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
        accounts: count,
        prep: RowMajorMatrix::new(prep, public_width),
        alpha: bytes(&c.alpha),
        beta: bytes(&c.beta),
        start: (bytes(&start.0), bytes(&start.1)),
        iv,
    };

    let table_ms = ms(begin);
    let public_setup = 0x5a4a4b2d7631u64;
    let msg = batch_intent(&[key], suite, epoch);
    let initial = wide_initial(&msg);
    let pis: Vec<_> = key.iter().map(|&v| Val::from_u8(v)).collect();
    let setup = config(&initial, Some(public_setup), profile);
    let now = Instant::now();
    let (pd, vk) = setup_preprocessed(&setup, &air, height.ilog2() as usize)
        .unwrap()
        .unwrap();
    let setup_ms = ms(now);
    let conf = config(&initial, None, profile);

    if matches!(mode, "verify" | "cross-vk" | "inspect") {
        assert_eq!(args.len(), 5);
        let data = std::fs::read(packet).unwrap();
        let now = Instant::now();
        let proof = checked_proof(&data).expect("canonical proof encoding");
        let deserialize_ms = ms(now);
        let verify = |candidate: &[u8; 32], epoch: u64, proof: &p3_uni_stark::Proof<Config>| {
            if !canonical_key(candidate) {
                return false;
            }
            let public: Vec<_> = candidate.iter().map(|&v| Val::from_u8(v)).collect();
            let intent = batch_intent(&[*candidate], suite, epoch);
            let verifier = config(&wide_initial(&intent), None, profile);
            verify_with_preprocessed(&verifier, &air, proof, &public, Some(&vk)).is_ok()
        };
        if mode == "cross-vk" {
            assert!(canonical_key(&key));
            assert!(!verify(&key, epoch, &proof));
            println!(
                "{}",
                serde_json::json!({"arm":ARM,"wrong_air_rejected":true})
            );
            return;
        }
        let now = Instant::now();
        assert!(verify(&key, epoch, &proof));
        let verify_ms = ms(now);
        if mode == "inspect" {
            let inputs = &proof.opening_proof.1.input_openings;
            assert_eq!(inputs.len(), 4); // random, trace, quotient, preprocessing
            let rows = &inputs[3].opened_values;
            assert_eq!(rows.len(), profile.queries);
            assert!(
                rows.iter()
                    .all(|batch| batch.len() == 1 && batch[0].len() == public_width)
            );
            let payload_bytes: u64 = rows
                .iter()
                .map(|batch| bincode::serialized_size(batch[0].as_slice()).unwrap() - 8)
                .sum();
            let ood = proof.opened_values.preprocessed_local().unwrap();
            assert!(proof.opened_values.preprocessed_next().is_none() && ood.len() == public_width);
            let ood_bytes = bincode::serialized_size(ood).unwrap() - 8;
            let mut pk = [255u8; 32];
            pk[0] = 236; // y = p - 1
            for sign in [0u8, 128] {
                pk[31] = 127 | sign;
                assert!(canonical_key(&pk) && !verify(&pk, epoch, &proof));
                let mut id = [0u8; 32];
                id[0] = 1;
                id[31] = sign;
                assert!(canonical_key(&id) && !verify(&id, epoch, &proof));
            }
            println!(
                "{}",
                serde_json::json!({"arm":ARM,"accepted":true,"queries":rows.len(),
                "fixed_query_width":public_width,"fixed_query_field_bytes":payload_bytes,
                "fixed_ood_extension_bytes":ood_bytes,"total_bytes":data.len(),
                "remaining_bytes":data.len() as u64-payload_bytes-ood_bytes,
                "identity_and_order_two_both_signs_rejected":true})
            );
            return;
        }
        let mut parity = key;
        parity[31] ^= 128;
        assert!(!verify(&parity, epoch, &proof));
        assert!(!verify(&key, epoch + 1, &proof));
        let other = hex32(RFC[if key == hex32(RFC[0].2) { 1 } else { 0 }].2);
        assert!(!verify(&other, epoch, &proof));
        let mut changed_msg = msg.clone();
        *changed_msg.last_mut().unwrap() ^= 1;
        assert!(
            verify_with_preprocessed(
                &config(&wide_initial(&changed_msg), None, profile),
                &air,
                &proof,
                &pis,
                Some(&vk)
            )
            .is_err()
        );

        let mut aliases = 0;
        for y in 0..19 {
            for sign in [0, 128] {
                let mut noncanonical = [255u8; 32];
                noncanonical[0] = 237 + y;
                noncanonical[31] = 127 | sign;
                assert!(!canonical_key(&noncanonical) && !verify(&noncanonical, epoch, &proof));
                aliases += 1;
            }
        }
        let mut damaged = data.clone();
        // Keep the bincode cap length intact and alter a byte of the trace root.
        damaged[8] ^= 1;
        assert!(!verify(&key, epoch, &checked_proof(&damaged).unwrap()));
        assert!(checked_proof(&data[..data.len() - 1]).is_none());
        let mut extra = data.clone();
        extra.push(0);
        assert!(checked_proof(&extra).is_none());
        println!(
            "{}",
            serde_json::json!({"arm":ARM,"accepted":true,"deserialize_ms":deserialize_ms,
            "verify_ms":verify_ms,"table_ms":table_ms,"setup_ms":setup_ms,"wrong_parity_rejected":true,
            "other_rfc_rejected":true,"wrong_epoch_rejected":true,"wrong_destination_rejected":true,
            "noncanonical_y_rejected":aliases,"changed_root_rejected":true,"truncation_rejected":true,
            "trailing_byte_rejected":true,"serialized_sha256":format!("{:x}",sha2::Sha256::digest(&data))})
        );
        return;
    }

    if mode == "shape" {
        let mut raw = sha2::Sha256::new();
        for row in air
            .prep
            .values
            .chunks_exact(public_width)
            .skip(CURVE0)
            .take(NWIN)
        {
            for v in &row[..P_SIG] {
                raw.update([v.as_canonical_u32() as u8]);
            }
        }
        let mut fixed = sha2::Sha256::new();
        for v in &air.prep.values {
            fixed.update(v.as_canonical_u32().to_le_bytes());
        }
        let (constraints, mul, mul_const, add, leaves) = symbolic_counts(&air);
        let domain = <Pcs as p3_commit::Pcs<Challenge, Challenger>>::natural_domain_for_degree(
            conf.pcs(),
            height,
        );
        let fri = FriRegime {
            log_blowup: 4,
            num_queries: 144,
            log_final_poly_len: 0,
            max_log_arity: 1,
            commit_pow_bits: 0,
            query_pow_bits: 0,
        };
        let par = StarkSecurityParams::from_air::<Val, Challenge, StackAir>(
            fri,
            &air,
            AirLayout::from_air(&air),
            domain,
            247,
            256,
            2,
            OpeningShape::hiding(8),
            GrindingSites::NONE,
        );
        println!(
            "{}",
            serde_json::json!({"arm":ARM,"height":height,"main_width":WIDTH,"fixed_width":public_width,
            "active_rows":stride,"curve_rows":NWIN,"constraints":constraints,"degree":par.air_max_constraint_degree,
            "quotient_chunks":par.num_quotient_chunks,"batched_functions":par.num_batched_functions,
            "nonconstant_products":mul,"constant_products":mul_const,"adds_subs_negs":add,"dag_leaves":leaves,
            "table_coordinate_bytes":NWIN*P_SIG,"table_coordinate_sha256":format!("{:x}",raw.finalize()),
            "all_fixed_u32le_sha256":format!("{:x}",fixed.finalize()),
            "vk_commitment_sha256":format!("{:x}",sha2::Sha256::digest(bincode::serialize(&vk.commitment).unwrap())),
            "start_bytes":[start.0.to_bytes_le(),start.1.to_bytes_le()]})
        );
        return;
    }

    assert!(matches!(mode, "prove" | "audit"));
    let seed = hex32(&args[5]);
    let now = Instant::now();
    let b = build(&c, &tables, &start, &seed, &kk, &iv);
    assert_eq!(b.pk, key);
    let mut flat: Vec<_> = b.rows.into_iter().take(stride).flatten().collect();
    flat.resize(height * WIDTH, Val::ZERO);
    let witness_ms = ms(now);
    let mut trace = RowMajorMatrix::new(flat, WIDTH);
    let digits: Vec<_> = windows()
        .iter()
        .map(|&(s, w)| {
            (0..w).fold(0usize, |d, j| {
                d | ((b.scalar.bit((s + j) as u64) as usize) << j)
            })
        })
        .collect();
    if mode == "audit" {
        use p3_air::check_all_constraints;
        let test = |m: &RowMajorMatrix<Val>| {
            check_all_constraints(&air, m, &pis, Some(1))
                .failures
                .is_empty()
        };
        assert!(test(&trace));
        let mut checks = Vec::new();
        let mut flip = |label: &str, row: usize, col: usize| {
            let at = row * WIDTH + col;
            let old = trace.values[at];
            trace.values[at] = if old == Val::ONE { Val::ZERO } else { Val::ONE };
            assert!(!test(&trace), "{label}");
            trace.values[at] = old;
            checks.push(label.to_owned());
        };
        flip("digest handover", 80, R0);
        flip("endpoint canonical x/parity", ENDROW, SBIT);
        flip("final short window bit", ENDROW - 1, R0 + 3);
        if ARM == "unsigned" {
            let z = CURVE0 + digits.iter().position(|&d| d == 0).unwrap();
            let n = CURVE0 + digits.iter().position(|&d| d != 0).unwrap();
            flip("zero flag", z, TOP);
            flip("fallback table x", z, USEL);
            flip("fallback candidate slope", z, LAMB);
            flip("fallback candidate output x", z, XPB);
            flip("held next accumulator", z + 1, XIN);
            flip("nonzero next accumulator", n + 1, YIN);
            flip("nonzero flag forged as zero", n, TOP);
        }
        println!(
            "{}",
            serde_json::json!({"arm":ARM,"trace_accepted":true,"rejected_trace_changes":checks})
        );
        return;
    }
    let now = Instant::now();
    let proof = prove_with_preprocessed(&conf, &air, trace, &pis, Some(&pd)).unwrap();
    let prove_ms = ms(now);
    let now = Instant::now();
    let bytes = bincode::serialize(&proof).unwrap();
    let serialize_ms = ms(now);
    std::fs::write(packet, &bytes).unwrap();
    println!(
        "{}",
        serde_json::json!({"arm":ARM,"key":encoded_key(&key),"epoch":epoch,"table_ms":table_ms,
        "setup_ms":setup_ms,"witness_ms":witness_ms,"prove_ms":prove_ms,"serialize_ms":serialize_ms,
        "proof_bytes":bytes.len(),"proof_sha256":format!("{:x}",sha2::Sha256::digest(&bytes)),
        "zero_digits":digits.iter().filter(|&&d| d==0).count()})
    );
}
