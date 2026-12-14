// Public-coin row sumcheck for the committed-root AIR, with a single linear-form commitment.
use super::*;
use p3_air::RowWindow;
use p3_matrix::dense::RowMajorMatrixView;
use p3_matrix::stack::VerticalPair;
use p3_uni_stark::VerifierConstraintFolder;

#[path = "forms.rs"]
mod forms;
#[path = "rows.rs"]
mod rows;

const HEAD: usize = 1024;
const TAIL: usize = 512;
const LOCAL_MASK: usize = 1536;
const NEXT_MASK: usize = 1600;
const SUM_MASK: usize = 1792;
const MASK_COEFFS: usize = 16;
type Term = (Point<Challenge>, Challenge);

include!("anza_layout.rs");

struct PrivateMasks {
    local: Vec<Challenge>,
    next: Vec<Challenge>,
    sum: Vec<Vec<Challenge>>,
}
impl PrivateMasks {
    fn new(rounds: usize, degrees: [usize; 2], rng: &mut StdRng) -> Self {
        let local = (0..WIDTH).map(|_| rng.random()).collect();
        let next = (0..WIDTH).map(|_| rng.random()).collect();
        let sum = (0..rounds)
            .map(|i| {
                (0..=degrees[usize::from(i > 0)])
                    .map(|_| rng.random())
                    .collect()
            })
            .collect();
        Self { local, next, sum }
    }
    fn centered(&self, round: usize, x: Challenge) -> Challenge {
        let p = &self.sum[round];
        let value = p.iter().rev().fold(Challenge::ZERO, |acc, c| acc * x + *c);
        value - (p[0] + p.iter().copied().sum::<Challenge>()).halve()
    }
}

fn tensor(trace: &[Val], h: usize, masks: &PrivateMasks) -> Poly<Val> {
    let stride = WIDTH.next_power_of_two();
    let mut table = Val::zero_vec(h * stride);
    for (out, row) in table
        .chunks_exact_mut(stride)
        .zip(trace.chunks_exact(WIDTH))
    {
        out[..WIDTH].copy_from_slice(row);
    }
    // Physical row = (high bits of the column, coefficient of the field basis).
    let group_width = stride / (h / D);
    assert!(
        group_width <= NEXT_MASK - LOCAL_MASK
            && LOCAL_MASK % group_width == 0
            && NEXT_MASK % group_width == 0
    );
    for (offset, columns) in [(LOCAL_MASK, &masks.local), (NEXT_MASK, &masks.next)] {
        let mut packed = Val::zero_vec(h * group_width);
        for (j, a) in columns.iter().enumerate() {
            for (limb, &v) in a.as_basis_coefficients_slice().iter().enumerate() {
                packed[(j / group_width * D + limb) * group_width + j % group_width] = v;
            }
        }
        for g in packed.chunks_exact_mut(D * group_width) {
            subset_sums(g, group_width);
        }
        for (dst, src) in table
            .chunks_exact_mut(stride)
            .zip(packed.chunks_exact(group_width))
        {
            dst[offset..offset + group_width].copy_from_slice(src);
        }
    }
    for (round, coeffs) in masks.sum.iter().enumerate() {
        let block =
            &mut table[round * stride + SUM_MASK..round * stride + SUM_MASK + MASK_COEFFS * D];
        for (dst, c) in block.chunks_exact_mut(D).zip(coeffs) {
            dst.copy_from_slice(c.as_basis_coefficients_slice());
        }
        subset_sums(block, 1);
    }
    Poly::new(table)
}

#[derive(Serialize, Deserialize)]
struct BooleanProof {
    cap: Cap,
    messages: Vec<Vec<Challenge>>,
    local: Vec<Challenge>,
    next: Vec<Challenge>,
    opening: Opening,
}
struct Instance<'a> {
    air: &'a StackAir,
    pis: &'a [Val],
    h: usize,
    engine: Engine,
    degrees: [usize; 2],
    prefix: Prefix,
}
impl<'a> Instance<'a> {
    fn new(air: &'a StackAir, pis: &'a [Val], intent: &[u8], profile: Settings) -> Self {
        let h = air.prep.height();
        let (degrees, _) = row_degrees(air);
        check_table(air);
        let hdr = [
            h,
            WIDTH,
            air.prep.width(),
            air.accounts,
            D,
            profile.bits,
            profile.log_rate,
            profile.fold,
            profile.mask_rate,
            profile.mask_len,
            degrees[0],
            degrees[1],
        ];
        let header: Vec<u8> = hdr.iter().flat_map(|x| (*x as u64).to_le_bytes()).collect();
        let prefix = Prefix([0; 64])
            .bind(
                b"anza-root/boolean-row-sumcheck/radix4-words/sha512-nine-salts/v1",
                &header,
            )
            .bind(b"packed-layout", &schema(h))
            .bind(b"fixed-table", &base_bytes(&air.prep.values))
            .bind(b"ordered-intent", intent)
            .bind(b"public-values", &base_bytes(pis));
        Self {
            air,
            pis,
            h,
            degrees,
            engine: profile.engine(bits(h * WIDTH.next_power_of_two())),
            prefix,
        }
    }
    fn rounds(&self, cap: &Cap) -> (Prefix, Challenge, Vec<Challenge>) {
        let prefix = self
            .prefix
            .bind(b"trace-and-masks", &bincode::serialize(cap).unwrap());
        let alpha = prefix.draw(b"constraint-fold");
        let mut ch = prefix.challenger(b"row-address");
        (
            prefix,
            alpha,
            (0..bits(self.h))
                .map(|_| ch.sample_algebra_element())
                .collect(),
        )
    }
    fn constraints(
        &self,
        local: &[Challenge],
        next: &[Challenge],
        fixed: &[Challenge],
        first: Challenge,
        last: Challenge,
        alpha: Challenge,
    ) -> Challenge {
        let view = |s| RowMajorMatrixView::new_row(s);
        let mut folder = VerifierConstraintFolder::<Config> {
            main: VerticalPair::new(view(local), view(next)),
            preprocessed: VerticalPair::new(view(fixed), view(fixed)),
            preprocessed_window: RowWindow::from_two_rows(fixed, fixed),
            periodic_values: &[],
            public_values: self.pis,
            is_first_row: first,
            is_last_row: last,
            is_transition: Challenge::ONE - last,
            alpha,
            accumulator: Challenge::ZERO,
        };
        self.air.eval(&mut folder);
        folder.accumulator
    }
    fn prove(&self, trace: Vec<Val>, honest: bool) -> BooleanProof {
        let masks = PrivateMasks::new(
            bits(self.h),
            self.degrees,
            &mut StdRng::from_rng(&mut rand::rng()),
        );
        let mut dummy = self.prefix.challenger(b"commit-only");
        let (cap, data) = self
            .engine
            .commit(tensor(&trace, self.h, &masks), &mut dummy)
            .unwrap();
        let (prefix, alpha, tau) = self.rounds(&cap);
        let claim = rows::sumcheck(self, &trace, &masks, prefix, alpha, &tau, honest);
        let opened = forms::requested(
            self,
            claim.prefix,
            &claim.local,
            &claim.next,
            &claim.point,
            &tau,
            alpha,
            claim.running,
        );
        let mut ch = opened.prefix.challenger(b"linear-opening");
        self.engine.observe_commitment(&cap, &mut ch);
        let opening = self
            .engine
            .open_linear_form(data, &opened.terms, opened.target, &mut ch)
            .unwrap();
        BooleanProof {
            cap,
            messages: claim.messages,
            local: claim.local,
            next: claim.next,
            opening,
        }
    }
    fn verify(&self, p: &BooleanProof) -> bool {
        if p.local.len() != WIDTH || p.next.len() != WIDTH || p.messages.len() != bits(self.h) {
            return false;
        }
        let (mut prefix, alpha, tau) = self.rounds(&p.cap);
        let mut point = Vec::new();
        let mut running = Challenge::ZERO;
        for (i, msg) in p.messages.iter().enumerate() {
            if msg.len() != self.degrees[usize::from(i > 0)] + 1 || msg[0] + msg[1] != running {
                return false;
            }
            let (bound, coin) = round_coin(prefix, msg);
            if i == 0 && (coin == Challenge::ZERO || coin == Challenge::ONE) {
                return false;
            }
            running = rows::interpolate(msg, coin);
            point.push(coin);
            prefix = bound;
        }
        let opened = forms::requested(
            self, prefix, &p.local, &p.next, &point, &tau, alpha, running,
        );
        self.engine
            .verify_linear_form(
                &p.cap,
                &p.opening,
                &opened.terms,
                opened.target,
                &mut opened.prefix.challenger(b"linear-opening"),
            )
            .is_ok()
    }
}

fn round_coin(old: Prefix, msg: &[Challenge]) -> (Prefix, Challenge) {
    let bound = old.bind(b"sumcheck-polynomial", &ext_bytes(msg));
    (bound, bound.draw(b"sumcheck-coordinate"))
}

#[path = "wire_checks.rs"]
mod wire_checks;

#[path = "anza_run.rs"]
pub(crate) mod anza_run;
