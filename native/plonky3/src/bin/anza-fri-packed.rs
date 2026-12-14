//! Native committed-root proof. Input order is commitment then compressed key.
//! Rows 0..80, 81..161 and 162..242 cover the three SHA-512 blocks.
//! Rows 243..305 add the signed windows. Row 306 checks the encoded key.
//! The fixed setup seed below is public. Proving uses fresh randomness.
use std::time::Instant;

use num_bigint::{BigInt, BigUint, Sign};
use p3_air::symbolic::AirLayout;
use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_challenger::{
    CanObserve, CanSample, CanSampleBits, FieldChallenger, GrindingChallenger, HashChallenger,
    SerializingChallenger32,
};
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_field::PrimeCharacteristicRing;
use p3_field::extension::BinomialExtensionField;
use p3_fri::{FriParameters, HidingFriPcs};
use p3_keccak::Keccak256Hash;
use p3_koala_bear::KoalaBear;
use p3_matrix::dense::RowMajorMatrix;
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_symmetric::{
    CompressionFunctionFromHasher, CryptographicHasher, Hash, MerkleCap, SerializingHasher,
};
use p3_uni_stark::{
    StarkConfig, get_max_constraint_degree, prove_with_preprocessed, setup_preprocessed,
    verify_with_preprocessed,
};
use rand::SeedableRng;
use rand::rngs::StdRng;
use std::sync::atomic::{AtomicU64, Ordering};

type Val = KoalaBear;
/// Keccak-256 with call/byte counters per role (0 leaf, 1 compression, 2 transcript).
#[derive(Clone, Copy, Debug)]
struct CountK {
    tag: usize,
}
static CALLS: [AtomicU64; 3] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
static BYTES: [AtomicU64; 3] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
impl CryptographicHasher<u8, [u8; 32]> for CountK {
    fn hash_iter<I: IntoIterator<Item = u8>>(&self, input: I) -> [u8; 32] {
        let v: Vec<u8> = input.into_iter().collect();
        CALLS[self.tag].fetch_add(1, Ordering::Relaxed);
        BYTES[self.tag].fetch_add(v.len() as u64, Ordering::Relaxed);
        Keccak256Hash {}.hash_iter(v)
    }
    fn hash_iter_slices<'a, I: IntoIterator<Item = &'a [u8]>>(&self, input: I) -> [u8; 32] {
        let v: Vec<u8> = input.into_iter().flat_map(|s| s.iter().copied()).collect();
        self.hash_iter(v)
    }
}
fn reset_counts() {
    for i in 0..3 {
        CALLS[i].store(0, Ordering::Relaxed);
        BYTES[i].store(0, Ordering::Relaxed);
    }
}
fn counts() -> [(u64, u64); 3] {
    core::array::from_fn(|i| {
        (
            CALLS[i].load(Ordering::Relaxed),
            BYTES[i].load(Ordering::Relaxed),
        )
    })
}
type ByteHash = CountK;
type FieldHash = SerializingHasher<ByteHash>;
type MyCompress = CompressionFunctionFromHasher<ByteHash, 2, 32>;
type ValMmcs = MerkleTreeHidingMmcs<Val, u8, FieldHash, MyCompress, StdRng, 2, 32, 4>;
type Challenge = BinomialExtensionField<Val, 4>;
type ChallengeMmcs = ExtensionMmcs<Val, Challenge, ValMmcs>;
type InnerCh = SerializingChallenger32<Val, HashChallenger<u8, ByteHash, 32>>;
type Challenger = LogCh;

// Forward challenger calls and retain the original in-memory sampling log.
#[derive(Clone)]
struct LogCh(InnerCh);
static CHLOG: std::sync::Mutex<Vec<(u8, usize, Vec<Val>)>> = std::sync::Mutex::new(Vec::new());
fn chlog(kind: u8, bits: usize, v: Vec<Val>) {
    CHLOG.lock().unwrap().push((kind, bits, v));
}
impl CanObserve<Val> for LogCh {
    fn observe(&mut self, v: Val) {
        self.0.observe(v)
    }
    fn observe_slice(&mut self, v: &[Val]) {
        self.0.observe_slice(v)
    }
}
impl CanObserve<Hash<Val, u8, 32>> for LogCh {
    fn observe(&mut self, v: Hash<Val, u8, 32>) {
        self.0.observe(v)
    }
}
impl CanObserve<MerkleCap<Val, [u8; 32]>> for LogCh {
    fn observe(&mut self, v: MerkleCap<Val, [u8; 32]>) {
        self.0.observe(v)
    }
}
impl<'a> CanObserve<&'a MerkleCap<Val, [u8; 32]>> for LogCh {
    fn observe(&mut self, v: &'a MerkleCap<Val, [u8; 32]>) {
        self.0.observe(v)
    }
}
impl CanSample<Val> for LogCh {
    fn sample(&mut self) -> Val {
        let v: Val = self.0.sample();
        chlog(0, 0, vec![v]);
        v
    }
}
impl CanSample<Challenge> for LogCh {
    fn sample(&mut self) -> Challenge {
        let v: Challenge = self.0.sample();
        chlog(
            1,
            0,
            p3_field::BasedVectorSpace::<Val>::as_basis_coefficients_slice(&v).to_vec(),
        );
        v
    }
}
impl CanSampleBits<usize> for LogCh {
    fn sample_bits(&mut self, bits: usize) -> usize {
        let v = self.0.sample_bits(bits);
        chlog(2, bits, vec![Val::from_u64(v as u64)]);
        v
    }
}
impl FieldChallenger<Val> for LogCh {
    fn sample_algebra_element<A: p3_field::BasedVectorSpace<Val>>(&mut self) -> A {
        let a: A = self.0.sample_algebra_element();
        chlog(1, 0, a.as_basis_coefficients_slice().to_vec());
        a
    }
}
impl GrindingChallenger for LogCh {
    type Witness = Val;
    fn grind(&mut self, bits: usize) -> Val {
        self.0.grind(bits)
    }
    fn check_witness(&mut self, bits: usize, w: Val) -> bool {
        self.0.check_witness(bits, w)
    }
}
type Dft = Radix2DitParallel<Val>;
type Pcs = HidingFriPcs<Val, Dft, ValMmcs, ChallengeMmcs, StdRng>;
type Config = StarkConfig<Pcs, Challenge, Challenger>;

/// `seed = None`: fresh OS randomness (proving). `Some(s)`: deterministic salts, used only for
/// the public preprocessed commitment so that any verifier can recompute the verifying key.
fn make_config(transcript_init: &[u8], seed: Option<u64>) -> Config {
    let mut seeder = match seed {
        Some(s) => StdRng::seed_from_u64(s),
        None => StdRng::from_rng(&mut rand::rng()),
    };
    let val_mmcs = ValMmcs::new(
        FieldHash::new(CountK { tag: 0 }),
        MyCompress::new(CountK { tag: 1 }),
        0,
        StdRng::from_rng(&mut seeder),
    );
    let fri_params = FriParameters {
        log_blowup: 3,
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: 32,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: 16,
        query_proof_of_work_bits: 16,
        mmcs: ChallengeMmcs::new(val_mmcs.clone()),
    };
    let pcs = Pcs::new(
        Dft::default(),
        val_mmcs,
        fri_params,
        4,
        StdRng::from_rng(&mut seeder),
    );
    Config::new(
        pcs,
        LogCh(InnerCh::from_hasher(
            transcript_init.to_vec(),
            CountK { tag: 2 },
        )),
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

/// (start bit, width) for window indices 0..62.
fn windows() -> Vec<(usize, usize)> {
    let mut w: Vec<(usize, usize)> = (0..62).map(|t| (3 + 4 * t, 4)).collect();
    w.push((251, 3));
    w
}

// ------------------------------------------------------------------ stacked layout
const ROWS: usize = 512;
const DEGREE_BITS: usize = 9;
const R0: usize = 0; // digest bits a_3..a_253 at row 242
const NR: usize = 251;
const SX: usize = 251; // digest bits 0, 1, 2, 254, 255 (row 242)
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
// SHA schedule and state reuse columns during the three hash segments.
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

const SEG: [usize; 3] = [0, 81, 162];
const CFC: usize = SCW; // scratch reused only on commit feed-forward
const _: () = assert!(CFC + 32 <= SHC);
const KBITS: usize = YPB;
const Y31: usize = YPB + 32;
const SBIT: usize = YPB + 39;
const CURVE0: usize = 243;
const NWIN: usize = 63;
const ENDROW: usize = CURVE0 + NWIN;
// Preprocessed columns: 8 table entries x (U, QY) x 32 bytes, then selectors and K limbs.
// The negated ordinate is not stored: N = QY + top * (p_bytes - 2 QY), a signed-digit
// representation of p - QY (digits in [-255, 255]); the zero-remainder carries absorb it.
const P_SIG: usize = 512;
const P_CACT: usize = 513;
const P_CFIRST: usize = 514;
const P_SACT: usize = 515;
const P_ATR: usize = 516; // RFC feed-forward row 242 (digest -> R)
const P_END: usize = 517;
const P_K: usize = 518;
const P_F0: usize = 522; // commit block first row
const P_F1: usize = 523; // derive block first row
const P_F2: usize = 524; // RFC block first row
const P_FFC: usize = 525; // commit feed-forward row
const P_FFD: usize = 526; // derive feed-forward row (transition into the RFC block)
const P_CARRY: usize = 527; // root carrier copy rows 0..80
const PW: usize = 528;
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
    labels: [[u64; 4]; 2],
}

impl BaseAir<Val> for StackAir {
    fn width(&self) -> usize {
        WIDTH
    }
    fn num_public_values(&self) -> usize {
        96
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
            pv(P_ATR),
            pv(P_END),
            pv(P_CFIRST),
        );

        let (f0, f1, f2, ffc, ffd, carrysel) = (
            pv(P_F0),
            pv(P_F1),
            pv(P_F2),
            pv(P_FFC),
            pv(P_FFD),
            pv(P_CARRY),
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
            builder.assert_zero((at80.clone() + f0.clone()) * boolean(e(lo[col])));
        }
        for col in TOP..USEL {
            builder.assert_zero(cact.clone() * boolean(e(lo[col])));
        }
        let sha = sact.clone() + at80.clone() + ffc.clone() + ffd.clone();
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
            // Curve transitions (rows 243..305 -> 244..306), digest hand-over (242 -> 243).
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
                // The digest bits still occupy physical positions 0..255 on row 242.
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
        // Segment first rows: IV, labels, padding; root carrier = W[4..7] in commit and derive blocks.
        let fany = f0.clone() + f1.clone() + f2.clone();
        for w in 0..8 {
            for i in 0..64 {
                builder.assert_zero(fany.clone() * (bit(st(w, i)) - k((self.iv[w] >> i) & 1)));
            }
        }
        for (fsel, lab) in [(f0.clone(), self.labels[0]), (f1.clone(), self.labels[1])] {
            for kx in 0..16 {
                if (4..8).contains(&kx) {
                    continue;
                }
                let v: u64 = if kx < 4 {
                    lab[kx]
                } else if kx == 8 {
                    1 << 63
                } else if kx == 15 {
                    512
                } else {
                    0
                };
                for d in 0..32 {
                    builder.assert_zero(
                        fsel.clone() * (schedule_digit(&lo, kx, d) - k((v >> (2 * d)) & 3)),
                    );
                }
            }
            for d in 0..128 {
                builder.assert_zero(
                    fsel.clone()
                        * (bit(2 * d) + k(2) * bit(2 * d + 1)
                            - schedule_digit(&lo, 4 + d / 32, d % 32)),
                );
            }
        }
        for kx in 4..16 {
            let v: u64 = if kx == 4 {
                1 << 63
            } else if kx == 15 {
                256
            } else {
                0
            };
            for d in 0..32 {
                builder
                    .assert_zero(f2.clone() * (schedule_digit(&lo, kx, d) - k((v >> (2 * d)) & 3)));
            }
        }
        {
            let mut tr = builder.when_transition();
            for c in 0..256 {
                tr.assert_zero(carrysel.clone() * (e(nx[R0 + c]) - bit(R0 + c)));
            }
            // Derive feed-forward (row 161): IV_i + state_i = next row's W[i] (sk_seed words), i < 4.
            for wi in 0..4 {
                let sw = colword(st(wi, 0));

                for l in 0..4 {
                    let cin = if l == 0 {
                        AB::Expr::ZERO
                    } else {
                        bit(SHC + 4 * wi + l - 1)
                    };
                    let lhs = k((self.iv[wi] >> (16 * l)) & 0xffff) + limb(&sw, l) + cin;
                    let rhs = schedule_limb(&nx, wi, l) + bit(SHC + 4 * wi + l) * k(1 << 16);
                    tr.assert_zero(ffd.clone() * (lhs - rhs));
                }
            }
        }
        // Commit feed-forward (row 80): IV_i + state_i = public commitment word i (big-endian bytes).
        for wi in 0..8 {
            let sw = colword(st(wi, 0));
            for l in 0..4 {
                let cin = if l == 0 {
                    AB::Expr::ZERO
                } else {
                    bit(CFC + 4 * wi + l - 1)
                };
                let lhs = k((self.iv[wi] >> (16 * l)) & 0xffff) + limb(&sw, l) + cin;
                let publimb: AB::Expr = Into::<AB::Expr>::into(pis[8 * wi + 7 - 2 * l])
                    + Into::<AB::Expr>::into(pis[8 * wi + 6 - 2 * l]) * k(256);
                builder.assert_zero(
                    ffc.clone() * (lhs - publimb - bit(CFC + 4 * wi + l) * k(1 << 16)),
                );
            }
        }
        // RFC feed-forward (row 242): H_i = IV_i + state_i mod 2^64, H bits = R (RFC order) + SX.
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

        // ---- endpoint row 306 ----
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
        builder
            .assert_zero(pend.clone() * (pis[64 + 31].into() - y31.clone() - s.clone() * k(128)));
        let delta = e(lo[LAMB]) - s;
        builder.assert_zero(pend.clone() * delta.clone() * (delta - k(2)));
        let ypub: Vec<AB::Expr> = (0..32)
            .map(|j| {
                if j == 31 {
                    y31.clone()
                } else {
                    pis[64 + j].into()
                }
            })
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

fn matrix(rows: &[Vec<Val>], w: usize) -> RowMajorMatrix<Val> {
    RowMajorMatrix::new(rows.iter().flatten().copied().collect(), w)
}

fn domain32(label: &[u8]) -> [u8; 32] {
    let mut o = [0u8; 32];
    o[..label.len()].copy_from_slice(label);
    o
}
fn words4(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_be_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}
fn label_block(label: &[u64; 4], root: &[u8; 32]) -> [u64; 16] {
    let mut w = [0u64; 16];
    w[..4].copy_from_slice(label);
    w[4..8].copy_from_slice(&words4(root));
    w[8] = 1 << 63;
    w[15] = 512;
    w
}

struct Built {
    rows: Vec<Vec<Val>>,
    pk: [u8; 32],
    scalar: BigUint,
    commitment: [u8; 64],
}

/// `root_derive` and `sk_trunc` exist only for negative controls (a derive block over a
/// different root; an RFC block over a modified sk_seed). Honest proving passes `None`.
fn build(
    c: &Ctx,
    tables: &[[(BigUint, BigUint); 8]],
    start: &(BigUint, BigUint),
    labels: &[[u64; 4]; 2],
    root: &[u8; 32],
    root_derive: Option<&[u8; 32]>,
    sk_edit: Option<fn(&mut [u8; 32])>,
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
    let fill = |rows: &mut Vec<Vec<Val>>, base: usize, sh: &ShaTrace| {
        for t in 0..=80 {
            let row = &mut rows[base + t];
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
                assert!(
                    na == sh.states[t + 1][0] && ne == sh.states[t + 1][4] && nw == sh.w[t + 16]
                );
                for l in 0..4 {
                    for bb in 0..3 {
                        row[SCA + 3 * l + bb] = Val::from_u64((ca[l] >> bb) & 1);
                        row[SCE + 3 * l + bb] = Val::from_u64((ce[l] >> bb) & 1);
                        row[SCW + 3 * l + bb] = Val::from_u64((cw[l] >> bb) & 1);
                    }
                }
            }
        }
    };
    // Commit segment, rows 0..80; feed-forward carries for all 8 words at row 80.
    let shc = sha512_words(&label_block(&labels[0], root), kk, iv);
    fill(&mut rows, SEG[0], &shc);
    for wi in 0..8 {
        let (cf, hv) = limb_carries(&[iv[wi], shc.states[80][wi]]);
        assert_eq!(hv, shc.digest[wi]);
        for l in 0..4 {
            rows[SEG[0] + 80][CFC + 4 * wi + l] = Val::from_u64(cf[l]);
        }
    }
    let mut commitment = [0u8; 64];
    for i in 0..8 {
        commitment[8 * i..8 * i + 8].copy_from_slice(&shc.digest[i].to_be_bytes());
    }
    // Root carrier rows 0..81 (columns 0..255 = W[4..7] bits).
    let rw = words4(root);
    for t in 0..=SEG[1] {
        for cix in 0..256 {
            rows[t][R0 + cix] = Val::from_u64((rw[cix / 64] >> (cix % 64)) & 1);
        }
    }
    // Derive segment, rows 81..161; sk_seed = digest words 0..3; carries at row 161.
    let shd = sha512_words(
        &label_block(&labels[1], root_derive.unwrap_or(root)),
        kk,
        iv,
    );
    fill(&mut rows, SEG[1], &shd);
    for wi in 0..4 {
        let (cf, hv) = limb_carries(&[iv[wi], shd.states[80][wi]]);
        assert_eq!(hv, shd.digest[wi]);
        for l in 0..4 {
            rows[SEG[1] + 80][SHC + 4 * wi + l] = Val::from_u64(cf[l]);
        }
    }
    let mut sk = [0u8; 32];
    for i in 0..4 {
        sk[8 * i..8 * i + 8].copy_from_slice(&shd.digest[i].to_be_bytes());
    }
    if let Some(f) = sk_edit {
        f(&mut sk);
    }
    // RFC segment, rows 162..242: SHA-512(sk_seed), feed-forward into R/SX at row 242.
    let mut rb = [0u64; 16];
    rb[..4].copy_from_slice(&words4(&sk));
    rb[4] = 1 << 63;
    rb[15] = 256;
    let sh = sha512_words(&rb, kk, iv);
    fill(&mut rows, SEG[2], &sh);
    let ffr = SEG[2] + 80;
    for wi in 0..4 {
        let (cf, hv) = limb_carries(&[iv[wi], sh.states[80][wi]]);
        assert_eq!(hv, sh.digest[wi]);
        for l in 0..4 {
            rows[ffr][SHC + 4 * wi + l] = Val::from_u64(cf[l]);
        }
    }
    let mut db = [0u8; 32];
    for i in 0..4 {
        db[8 * i..8 * i + 8].copy_from_slice(&sh.digest[i].to_be_bytes());
    }
    let dbit = |kbit: usize| ((db[kbit / 8] >> (kbit % 8)) & 1) as u64;
    for kbit in 3..=253 {
        rows[ffr][R0 + kbit - 3] = Val::from_u64(dbit(kbit));
    }
    for (ix, kbit) in [0usize, 1, 2, 254, 255].iter().enumerate() {
        rows[ffr][SX + ix] = Val::from_u64(dbit(*kbit));
    }
    let mut scalar = BigUint::from_bytes_le(&db);
    for b in [0u64, 1, 2, 255] {
        scalar.set_bit(b, false);
    }
    scalar.set_bit(254, true);
    // Curve rows 243..305.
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
    Built {
        rows,
        pk,
        scalar,
        commitment,
    }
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

fn sha512_words(block: &[u64; 16], kk: &[u64; 80], iv: &[u64; 8]) -> ShaTrace {
    let mut w = vec![0u64; 96];
    w[..16].copy_from_slice(block);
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

/// Synthetic public request bound into the transcript.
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
    /// Transcript seed: Keccak256("OPUS/p3-intent/v1\0" || u32 len || intent).
    fn transcript_init(&self) -> Vec<u8> {
        let enc = self.encode();
        let mut msg = b"OPUS/p3-intent/v1\0".to_vec();
        msg.extend((enc.len() as u32).to_le_bytes());
        msg.extend(enc);
        Keccak256Hash {}.hash_iter(msg).to_vec()
    }
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.0
}

/// Public test vectors in roots.jsonl.
const ANZA: [(&str, &str, &str); 5] = [
    (
        "0707070707070707070707070707070707070707070707070707070707070707",
        "01ff798a056fb4a4251316d59ea3fe21e91e56dd6bcb69db03dd27f2068d9aa2cac0ccf26fd39f4ccbac008ad8c1c070f851d2c464b0e7bbde4f86bb0e2fe1dc",
        "8496f37b16de2c7cd0e485a5c4519a15794a05b40d34c5f1ab1e7c2c962a6611",
    ),
    (
        "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
        "041f7c58a8104562301e874612256fdc36f94f8e4bfcf4e72a68cb73c5fea177e33519f7ff4733bf717dd7f6f292878ad7faa23718a8148aabf3a81b2b3f83d4",
        "26d1819ec50005db1a7e7b6cb085f6c5e71b631e7d2920bfe022c031ab3002cc",
    ),
    (
        "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
        "d9bf5ff6953708c248039ef0501e7ad1bb6b8452f4709e93ecaf63a0ad133110f5fadfd3378365de0f0cbf8779709c0481ed2aa3372ee0d5dce9089733e6431b",
        "4dd933b7a0bc32a005708655e6b0f1dbe60ac1fcb8e47913b4249bd6a008fc18",
    ),
    (
        "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
        "b0f3ff6f11ffa2b9a916af2ed81d239b777bf07faa56a014c22207482a83acc68a52955a813dde88b99a2e3a6db03b090ddff279c40caaf4fbd4bf7bf2392312",
        "1b1f09492b61905f011db5ff54625b7c25f47bdc1dcf646b871a8da739fcc003",
    ),
    (
        "833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42",
        "b4d1fec704251090ba6b009afdf0059003366d3fc32803867da9228fbb756ba3a39a3baabf180e359b43f92c2dee0d00a48b58cefa2ead8a1280a27edf8dc613",
        "fc8a00aa929b23001d3657c4d80e69f64cd2a9d4e19bb9eb3d5bd500da380596",
    ),
];
fn hexn<const N: usize>(s: &str) -> [u8; N] {
    core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

fn main() {
    let arg = std::env::args().nth(1).unwrap_or_else(|| "anza1".into());
    let c = Ctx::new();

    let (kk, iv) = sha_consts();
    let labels = [
        words4(&domain32(b"ed25519-pokos/commit/v1")),
        words4(&domain32(b"ed25519-pokos/derive-sk/v1")),
    ];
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
        for &s0 in &SEG {
            if (s0..s0 + 80).contains(&t) {
                row[P_SACT] = Val::ONE;
                for l in 0..4 {
                    row[P_K + l] = Val::from_u64((kk[t - s0] >> (16 * l)) & 0xffff);
                }
            }
        }
        if t == SEG[0] {
            row[P_F0] = Val::ONE;
        }
        if t == SEG[1] {
            row[P_F1] = Val::ONE;
        }
        if t == SEG[2] {
            row[P_F2] = Val::ONE;
        }
        if t == SEG[0] + 80 {
            row[P_FFC] = Val::ONE;
        }
        if t == SEG[1] + 80 {
            row[P_FFD] = Val::ONE;
        }
        if t == SEG[2] + 80 {
            row[P_ATR] = Val::ONE;
        }
        if t < SEG[1] {
            row[P_CARRY] = Val::ONE;
        }
        if t == ENDROW {
            row[P_END] = Val::ONE;
        }
    }
    let k0 = (BigUint::from(1u8) << 254usize) + (BigUint::from(1u8) << 253usize) - 4u8;
    let o = c.mul(&k0);
    let start = c.wpoint(&o); // basis P: accumulator [k0]B in G, no T2
    let mk_air = |labels: [[u64; 4]; 2]| StackAir {
        prep: RowMajorMatrix::new(prep.clone(), PW),
        alpha: bytes(&c.alpha),
        beta: bytes(&c.beta),
        start: (bytes(&start.0), bytes(&start.1)),
        iv,
        labels,
    };
    let air = mk_air(labels);
    let degree = get_max_constraint_degree::<Val, _>(&air, AirLayout::from_air(&air), ROWS);
    // Check a locally generated proof against the 96 public bytes and the
    // fixed benchmark request. No fixture or witness is loaded on this path.
    if arg == "--verify" {
        let bytes = std::fs::read("public.bin").expect("public.bin");
        assert_eq!(bytes.len(), 96);
        let pk: [u8; 32] = bytes[64..].try_into().unwrap();
        let mut y = pk;
        y[31] &= 127;
        let y = BigUint::from_bytes_le(&y);
        assert!(y < c.p);
        if y == BigUint::from(1u8) || &y + 1u8 == c.p {
            assert_eq!(pk[31] >> 7, 0);
        }
        let pis = bytes
            .iter()
            .map(|&b| Val::from_u64(b as u64))
            .collect::<Vec<_>>();
        let intent = Intent {
            relation: b"anza-root-to-commit-and-key/p3-packed-v1".to_vec(),
            chain: [17; 32],
            program: [18; 32],
            old_key: pk,
            nonce: 7,
            expires_at_slot: 12000,
            suite: 65535,
            destination: vec![19; 64],
        };
        let init = intent.transcript_init();
        const VK_SEED: u64 = 0x4f50_5553_616e_7a31;

        let (_, vk) = setup_preprocessed(&make_config(&init, Some(VK_SEED)), &air, DEGREE_BITS)
            .expect("setup")
            .expect("preprocessed");

        let config = make_config(&init, None);
        let wire = std::fs::read("proof.bin").expect("proof.bin");
        let proof: p3_uni_stark::Proof<Config> = bincode::deserialize(&wire).expect("decode");
        assert_eq!(bincode::serialize(&proof).unwrap(), wire);
        assert!(verify_with_preprocessed(&config, &air, &proof, &pis, Some(&vk)).is_ok());
        let mut changed = pis;
        changed[0] = Val::from_u64((bytes[0] ^ 1) as u64);
        assert!(verify_with_preprocessed(&config, &air, &proof, &changed, Some(&vk)).is_err());
        println!("verified public inputs and rejected changed commitment");
        return;
    }

    let i: usize = arg
        .strip_prefix("anza")
        .expect("anza1..anza5")
        .parse()
        .unwrap();
    let (r, cm, pk) = ANZA[i - 1];
    let label = format!("anza_vector{i}");
    let root = hexn::<32>(r);
    let expect = Some((hexn::<64>(cm), hexn::<32>(pk)));
    let t = Instant::now();
    let built = build(&c, &tables, &start, &labels, &root, None, None, &kk, &iv);
    let witness_ms = ms(t);
    // Native cross-checks: the scalar's key equals the built key; the fixture values match.
    let direct = c.mul(&built.scalar);
    let enc = &direct.1 | ((&direct.0 & BigUint::from(1u8)) << 255usize);
    let mut dpk = [0u8; 32];
    for (i, b) in enc.to_bytes_le().iter().enumerate() {
        dpk[i] = *b;
    }
    let native_ok = dpk == built.pk;
    let fixture_ok = expect
        .as_ref()
        .map(|(cm, pk)| *cm == built.commitment && *pk == built.pk);
    let pis_of = |cm: &[u8; 64], pk: &[u8; 32]| -> Vec<Val> {
        cm.iter()
            .chain(pk.iter())
            .map(|&b| Val::from_u64(b as u64))
            .collect()
    };
    let (cm, pk) = expect.expect("benchmark requires an upstream fixture");
    assert_eq!((cm, pk), (built.commitment, built.pk));
    let pis = pis_of(&cm, &pk);
    let intent = Intent {
        relation: b"anza-root-to-commit-and-key/p3-packed-v1".to_vec(),
        chain: [17; 32],
        program: [18; 32],
        old_key: built.pk,
        nonce: 7,
        expires_at_slot: 12000,
        suite: 65535,
        destination: vec![19; 64],
    };
    let init = intent.transcript_init();
    const VK_SEED: u64 = 0x4f50_5553_616e_7a31;
    let t = Instant::now();
    let (pdata, vk) = setup_preprocessed(&make_config(&init, Some(VK_SEED)), &air, DEGREE_BITS)
        .expect("setup")
        .expect("preprocessed");
    let setup_ms = ms(t);
    let config = make_config(&init, None);
    let trace = matrix(&built.rows, WIDTH);
    let t = Instant::now();
    let proof =
        prove_with_preprocessed(&config, &air, trace.clone(), &pis, Some(&pdata)).expect("prove");
    let prove_ms = ms(t);
    let wire = bincode::serialize(&proof).unwrap();
    let size = wire.len();
    std::fs::write("proof.bin", &wire).unwrap();
    let t = Instant::now();
    let proof: p3_uni_stark::Proof<Config> = bincode::deserialize(&wire).unwrap();
    let decode_ms = ms(t);
    eprintln!("decode_ms={decode_ms}");
    let vconfig = make_config(&init, None);
    reset_counts();
    let t = Instant::now();
    let ok = verify_with_preprocessed(&vconfig, &air, &proof, &pis, Some(&vk)).is_ok();
    let verify_ms = ms(t);
    let kc = counts();

    let mut rej: Vec<(String, bool)> = Vec::new();
    let vfy = |pf: &p3_uni_stark::Proof<Config>, pv: &[Val]| {
        verify_with_preprocessed(&vconfig, &air, pf, pv, Some(&vk)).is_ok()
    };
    let reprove = |b: &Built, pv: &[Val]| {
        prove_with_preprocessed(&config, &air, matrix(&b.rows, WIDTH), pv, Some(&pdata))
            .map_or(true, |pf| !vfy(&pf, pv))
    };
    // Public statement changes against the honest proof.
    let mut bad = pis.clone();
    bad[5] = Val::from_u64((built.commitment[5] ^ 1) as u64);
    rej.push(("wrong_commitment_byte".into(), !vfy(&proof, &bad)));
    let mut bad = pis.clone();
    bad[64] = Val::from_u64((built.pk[0] ^ 1) as u64);
    rej.push(("wrong_old_key_byte".into(), !vfy(&proof, &bad)));
    let oi = if label == "anza_vector1" { 1 } else { 0 };
    let (_, ocm, opk) = ANZA[oi];
    rej.push((
        "other_fixture_key".into(),
        !vfy(&proof, &pis_of(&built.commitment, &hexn::<32>(opk))),
    ));
    rej.push((
        "other_fixture_commitment".into(),
        !vfy(&proof, &pis_of(&hexn::<64>(ocm), &built.pk)),
    ));
    let mut other = Intent {
        relation: intent.relation.clone(),
        chain: intent.chain,
        program: intent.program,
        old_key: intent.old_key,
        nonce: intent.nonce + 1,
        expires_at_slot: intent.expires_at_slot,
        suite: intent.suite,
        destination: intent.destination.clone(),
    };
    rej.push((
        "intent_nonce_plus1".into(),
        verify_with_preprocessed(
            &make_config(&other.transcript_init(), None),
            &air,
            &proof,
            &pis,
            Some(&vk),
        )
        .is_err(),
    ));
    other.nonce -= 1;
    other.destination[0] ^= 1;
    rej.push((
        "intent_destination_changed".into(),
        verify_with_preprocessed(
            &make_config(&other.transcript_init(), None),
            &air,
            &proof,
            &pis,
            Some(&vk),
        )
        .is_err(),
    ));
    // Wrong labels: a prover AIR with a different label (honest witness for that label), the
    // verifier keeps the published labels.
    for (name, which, lab) in [
        (
            "wrong_commit_label",
            0usize,
            b"ed25519-pokos/commit/v2".as_slice(),
        ),
        (
            "wrong_derive_label",
            1,
            b"ed25519-pokos/derive-sk/v2".as_slice(),
        ),
    ] {
        let mut l2 = labels;
        l2[which] = words4(&domain32(lab));
        let air2 = mk_air(l2);
        let b2 = build(&c, &tables, &start, &l2, &root, None, None, &kk, &iv);
        let pv2 = pis_of(&b2.commitment, &b2.pk);
        let cfg2 = make_config(&init, None);
        let rejected =
            prove_with_preprocessed(&cfg2, &air2, matrix(&b2.rows, WIDTH), &pv2, Some(&pdata))
                .map_or(true, |pf| !vfy(&pf, &pv2) && !vfy(&pf, &pis));
        rej.push((name.into(), rejected));
    }
    // Seed splicing / truncation: the derive block over a different root (one bit flipped; last
    // byte dropped to zero), and an RFC block over a truncated sk_seed; public values from the
    // spliced witness's own outputs, so only the binding constraints can reject.
    let mut r2 = root;
    r2[0] ^= 0x01;
    let b = build(
        &c,
        &tables,
        &start,
        &labels,
        &root,
        Some(&r2),
        None,
        &kk,
        &iv,
    );
    rej.push((
        "derive_root_bitflip".into(),
        reprove(&b, &pis_of(&b.commitment, &b.pk)),
    ));
    let mut r3 = root;
    r3[31] = 0;
    let b = build(
        &c,
        &tables,
        &start,
        &labels,
        &root,
        Some(&r3),
        None,
        &kk,
        &iv,
    );
    rej.push((
        "derive_root_truncated".into(),
        reprove(&b, &pis_of(&b.commitment, &b.pk)),
    ));
    fn trunc(sk: &mut [u8; 32]) {
        sk[31] = 0;
    }
    let b = build(
        &c,
        &tables,
        &start,
        &labels,
        &root,
        None,
        Some(trunc),
        &kk,
        &iv,
    );
    rej.push((
        "sk_seed_truncated".into(),
        reprove(&b, &pis_of(&b.commitment, &b.pk)),
    ));
    let mut tv = trace.values.clone();
    tv[40 * WIDTH + R0 + 77] = Val::ONE - tv[40 * WIDTH + R0 + 77];
    rej.push((
        "tampered_root_carrier_row40".into(),
        prove_with_preprocessed(
            &config,
            &air,
            RowMajorMatrix::new(tv, WIDTH),
            &pis,
            Some(&pdata),
        )
        .map_or(true, |pf| !vfy(&pf, &pis)),
    ));
    let all = rej.iter().all(|(_, b)| *b);
    let rj: Vec<String> = rej.iter().map(|(n, b)| format!("\"{n}\":{b}")).collect();
    println!(
        "{{\"experiment\":\"koalabear_anza_full_root_to_commit_and_key\",\"input\":\"{label}\",\"rows\":{ROWS},\"width\":{WIDTH},\"preprocessed_width\":{PW},\
\"public_values\":96,\"max_constraint_degree\":{degree},\"log_blowup\":3,\"num_queries\":32,\"commit_pow_bits\":16,\"query_pow_bits\":16,\"random_codewords\":4,\
\"witness_ms\":{witness_ms:.1},\"setup_ms\":{setup_ms:.1},\"prove_ms\":{prove_ms:.1},\"verify_ms\":{verify_ms:.1},\"proof_bytes_bincode\":{size},\
\"native_key_matches\":{native_ok},\"fixture_matches\":{},\"honest_verified\":{ok},\
\"verify_keccak\":{{\"leaf_calls\":{},\"leaf_bytes\":{},\"compress_calls\":{},\"transcript_calls\":{},\"transcript_bytes\":{}}},\
\"rejections\":{{{}}},\"all_rejected\":{all}}}",
        fixture_ok.map_or("null".to_string(), |b| b.to_string()),
        kc[0].0,
        kc[0].1,
        kc[1].0,
        kc[2].0,
        kc[2].1,
        rj.join(",")
    );
    assert!(ok && native_ok && fixture_ok.unwrap_or(true) && all);
}
