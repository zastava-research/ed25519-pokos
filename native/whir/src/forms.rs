use super::*;

pub(super) struct OpeningForm {
    pub(super) terms: Vec<Term>,
    pub(super) target: Challenge,
    pub(super) prefix: Prefix,
}

fn binary(value: usize, size: usize) -> Vec<Challenge> {
    (0..size)
        .rev()
        .map(|b| Challenge::from_bool(value & (1 << b) != 0))
        .collect()
}
fn suffix(offset: usize, free: &[Challenge]) -> Vec<Challenge> {
    let b = bits(WIDTH.next_power_of_two());
    assert_eq!(offset % (1 << free.len()), 0);
    [binary(offset >> free.len(), b - free.len()), free.to_vec()].concat()
}
fn trace_terms(terms: &mut Vec<Term>, row: &[Challenge], address: &[Challenge], weight: Challenge) {
    for (offset, width) in [(0, HEAD), (HEAD, TAIL)] {
        let n = address.len() - bits(width);
        let prefix = (0..n)
            .map(|i| {
                if offset & (1 << (address.len() - i - 1)) != 0 {
                    address[i]
                } else {
                    Challenge::ONE - address[i]
                }
            })
            .product::<Challenge>();
        terms.push((
            Point::new([row, &suffix(offset, &address[n..])].concat()),
            weight * prefix,
        ));
    }
}
/// sum_b eq(r,b) T(b+1 mod 2^h), partitioned by the least-significant zero of b.
fn rotated_terms(
    terms: &mut Vec<Term>,
    row: &[Challenge],
    address: &[Challenge],
    scale: Challenge,
) {
    let mut carry = scale;
    for pivot in (0..row.len()).rev() {
        let mut successor = row.to_vec();
        successor[pivot] = Challenge::ONE;
        successor[pivot + 1..].fill(Challenge::ZERO);
        trace_terms(
            terms,
            &successor,
            address,
            carry * (Challenge::ONE - row[pivot]),
        );
        carry *= row[pivot];
    }
    trace_terms(terms, &Challenge::zero_vec(row.len()), address, carry);
}
fn mask_point(h: usize, offset: usize, address: &[Challenge]) -> Point<Challenge> {
    let g = bits(h / D);
    let u = Challenge::from_basis_coefficients_fn(|i| Val::from_bool(i == 1));
    let limb = Point::expand_from_univariate(u, bits(D));
    Point::new(
        [
            &address[..g],
            limb.as_slice(),
            &suffix(offset, &address[g..]),
        ]
        .concat(),
    )
}
fn polynomial_point(h: usize, idx: usize, x: Challenge) -> Point<Challenge> {
    let u = Challenge::from_basis_coefficients_fn(|i| Val::from_bool(i == 1));
    let limb = Point::expand_from_univariate(u, bits(D));
    let coef = Point::expand_from_univariate(x, bits(MASK_COEFFS));
    Point::new(
        [
            binary(idx, bits(h)),
            suffix(SUM_MASK, &[coef.as_slice(), limb.as_slice()].concat()),
        ]
        .concat(),
    )
}

pub(super) fn requested(
    st: &Instance<'_>,
    branch: Prefix,
    local: &[Challenge],
    next: &[Challenge],
    r: &[Challenge],
    tau: &[Challenge],
    alpha: Challenge,
    claim: Challenge,
) -> OpeningForm {
    let prefix = branch
        .bind(b"masked-local", &ext_bytes(local))
        .bind(b"masked-next", &ext_bytes(next));
    let mut coins = prefix.challenger(b"column-and-equation-coins");
    let address: Vec<_> = (0..bits(WIDTH.next_power_of_two()))
        .map(|_| coins.sample_algebra_element())
        .collect();
    let next_weight: Challenge = coins.sample_algebra_element();
    let sum_weight: Challenge = coins.sample_algebra_element();
    let w = rows::boolean_weights(r);
    let mut fixed = Challenge::zero_vec(st.air.prep.width());
    for (&weight, row) in w.iter().zip(st.air.prep.values.chunks_exact(fixed.len())) {
        for (sum, &v) in fixed.iter_mut().zip(row) {
            *sum += weight * v;
        }
    }
    let folded = st.constraints(local, next, &fixed, w[0], w[w.len() - 1], alpha);
    let eq = tau
        .iter()
        .zip(r)
        .map(|(&a, &b)| a * b + (Challenge::ONE - a) * (Challenge::ONE - b))
        .product::<Challenge>();
    let mask_value = claim - eq * folded;
    let target = column_claim(local, &address)
        + next_weight * column_claim(next, &address)
        + sum_weight * mask_value;
    let mut terms = Vec::new();
    trace_terms(&mut terms, r, &address, Challenge::ONE);
    rotated_terms(&mut terms, r, &address, next_weight);
    let vanish = r[0] * (r[0] - Challenge::ONE);
    terms.push((mask_point(st.h, LOCAL_MASK, &address), vanish));
    terms.push((mask_point(st.h, NEXT_MASK, &address), next_weight * vanish));
    for (i, &x) in r.iter().enumerate() {
        terms.push((polynomial_point(st.h, i, x), sum_weight));
        for endpoint in [Challenge::ZERO, Challenge::ONE] {
            terms.push((polynomial_point(st.h, i, endpoint), -sum_weight.halve()));
        }
    }
    OpeningForm {
        terms,
        target,
        prefix,
    }
}
