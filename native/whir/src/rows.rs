use super::*;

pub(super) fn boolean_weights(r: &[Challenge]) -> Vec<Challenge> {
    let mut weights = vec![Challenge::ONE];
    for &x in r {
        weights = weights
            .into_iter()
            .flat_map(|w| [w * (Challenge::ONE - x), w * x])
            .collect();
    }
    weights
}
/// Lagrange interpolation from 0,1,...,d. Degrees in this experiment are at most ten.
pub(super) fn interpolate(y: &[Challenge], r: Challenge) -> Challenge {
    let mut total = Challenge::ZERO;
    for (i, &v) in y.iter().enumerate() {
        let mut numerator = Challenge::ONE;
        let mut denominator = Val::ONE;
        for j in 0..y.len() {
            if i != j {
                numerator *= r - Challenge::from_usize(j);
                denominator *= Val::from_usize(i) - Val::from_usize(j);
            }
        }
        total += v * numerator * denominator.inverse();
    }
    total
}

pub(super) struct RowClaim {
    pub(super) prefix: Prefix,
    pub(super) messages: Vec<Vec<Challenge>>,
    pub(super) local: Vec<Challenge>,
    pub(super) next: Vec<Challenge>,
    pub(super) point: Vec<Challenge>,
    pub(super) running: Challenge,
}

pub(super) fn sumcheck(
    st: &Instance<'_>,
    trace: &[Val],
    masks: &PrivateMasks,
    mut prefix: Prefix,
    alpha: Challenge,
    tau: &[Challenge],
    honest: bool,
) -> RowClaim {
    let fixed_width = st.air.prep.width();
    let width = 2 * WIDTH + fixed_width;
    let mut rows = Vec::with_capacity(st.h * width);
    for i in 0..st.h {
        let next = (i + 1) % st.h;
        rows.extend(
            trace[i * WIDTH..(i + 1) * WIDTH]
                .iter()
                .copied()
                .map(Challenge::from),
        );
        rows.extend(
            trace[next * WIDTH..(next + 1) * WIDTH]
                .iter()
                .copied()
                .map(Challenge::from),
        );
        rows.extend(
            st.air.prep.values[i * fixed_width..(i + 1) * fixed_width]
                .iter()
                .copied()
                .map(Challenge::from),
        );
    }
    let mut point = Vec::new();
    let mut messages = Vec::new();
    let (mut prefix_eq, mut first, mut last) = (Challenge::ONE, Challenge::ONE, Challenge::ONE);
    let (mut previous_masks, mut running, mut vanish) =
        (Challenge::ZERO, Challenge::ZERO, Challenge::ZERO);
    let mut buffer = Challenge::zero_vec(width);
    for (i, &target) in tau.iter().enumerate() {
        let suffix = boolean_weights(&tau[i + 1..]);
        let half = suffix.len() * width;
        let mut msg = Vec::new();
        for j in 0..=st.degrees[usize::from(i > 0)] {
            let t = Challenge::from_usize(j);
            let scale = if i == 0 {
                t * (t - Challenge::ONE)
            } else {
                vanish
            };
            let mut sum = Challenge::ZERO;
            let left = rows[..half].chunks_exact(width);
            let right = rows[half..].chunks_exact(width);
            for (k, (a, b)) in left.zip(right).enumerate() {
                for ((dst, &v), &w) in buffer.iter_mut().zip(a).zip(b) {
                    *dst = v + t * (w - v);
                }
                for (v, &m) in buffer[..WIDTH].iter_mut().zip(&masks.local) {
                    *v += scale * m;
                }
                for (v, &m) in buffer[WIDTH..2 * WIDTH].iter_mut().zip(&masks.next) {
                    *v += scale * m;
                }
                let first_row = if k == 0 {
                    first * (Challenge::ONE - t)
                } else {
                    Challenge::ZERO
                };
                let last_row = if k == suffix.len() - 1 {
                    last * t
                } else {
                    Challenge::ZERO
                };
                let c = st.constraints(
                    &buffer[..WIDTH],
                    &buffer[WIDTH..2 * WIDTH],
                    &buffer[2 * WIDTH..],
                    first_row,
                    last_row,
                    alpha,
                );
                sum += suffix[k] * c;
            }
            let eq = t * target + (Challenge::ONE - t) * (Challenge::ONE - target);
            let pad = Challenge::from_usize(suffix.len()) * (previous_masks + masks.centered(i, t));
            msg.push(prefix_eq * eq * sum + pad);
        }
        if honest {
            assert_eq!(msg[0] + msg[1], running, "round {i} consistency");
        }
        let (bound, coin) = round_coin(prefix, &msg);
        prefix = bound;
        if i == 0 {
            assert!(coin != Challenge::ZERO && coin != Challenge::ONE);
            vanish = coin * (coin - Challenge::ONE);
        }
        previous_masks += masks.centered(i, coin);
        prefix_eq *= coin * target + (Challenge::ONE - coin) * (Challenge::ONE - target);
        first *= Challenge::ONE - coin;
        last *= coin;
        running = interpolate(&msg, coin);
        messages.push(msg);
        point.push(coin);
        let (left, right) = rows.split_at_mut(half);
        for (v, &w) in left.iter_mut().zip(right.iter()) {
            *v += coin * (w - *v);
        }
        rows.truncate(half);
    }
    let local = rows[..WIDTH]
        .iter()
        .zip(&masks.local)
        .map(|(&v, &m)| v + vanish * m)
        .collect::<Vec<_>>();
    let next = rows[WIDTH..2 * WIDTH]
        .iter()
        .zip(&masks.next)
        .map(|(&v, &m)| v + vanish * m)
        .collect::<Vec<_>>();
    assert_eq!(
        running,
        prefix_eq * st.constraints(&local, &next, &rows[2 * WIDTH..], first, last, alpha)
            + previous_masks
    );
    RowClaim {
        prefix,
        messages,
        local,
        next,
        point,
        running,
    }
}
