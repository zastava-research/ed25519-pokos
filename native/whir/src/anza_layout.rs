// Compact (1,427-column) Anza layout for the Boolean-row WHIR driver.
// row_degrees and schema follow the radix-four word layout of the RFC driver; check_table is
// the single-account analogue of its marker check.
// The first coordinate enters private local/next masks quadratically.
// All remaining row coordinates, fixed columns and row selectors enter linearly.
use p3_air::symbolic::{BaseEntry, BaseLeaf, SymbolicExpr, SymbolicExpression};

fn weighted_degree(expr: &SymbolicExpression<Val>, main: usize) -> usize {
    match expr {
        SymbolicExpr::Leaf(BaseLeaf::Constant(_)) => 0,
        SymbolicExpr::Leaf(BaseLeaf::Variable(v)) => match v.entry {
            BaseEntry::Public => 0,
            BaseEntry::Main { .. } => main,
            BaseEntry::Preprocessed { .. } => 1,
            BaseEntry::Periodic => panic!("unhandled periodic column"),
        },
        SymbolicExpr::Leaf(_) => 1,
        SymbolicExpr::Add { x, y, .. } | SymbolicExpr::Sub { x, y, .. } => {
            weighted_degree(x, main).max(weighted_degree(y, main))
        }
        SymbolicExpr::Neg { x, .. } => weighted_degree(x, main),
        SymbolicExpr::Mul { x, y, .. } => weighted_degree(x, main) + weighted_degree(y, main),
    }
}

fn row_degrees(air: &StackAir) -> ([usize; 2], usize) {
    let c = p3_uni_stark::get_symbolic_constraints(air, AirLayout::from_air(air));
    let degrees =
        [2, 1].map(|weight| 1 + c.iter().map(|e| weighted_degree(e, weight)).max().unwrap());
    assert!(degrees.iter().all(|d| *d < MASK_COEFFS));
    (degrees, c.len())
}

fn schema(h: usize) -> Vec<u8> {
    let stride = WIDTH.next_power_of_two();
    let group = stride / (h / D);
    assert_eq!((WIDTH, stride), (1427, 2048));
    assert!(HEAD.is_power_of_two() && TAIL.is_power_of_two() && HEAD % TAIL == 0);
    assert!(WIDTH <= HEAD + TAIL && HEAD + TAIL <= LOCAL_MASK);
    assert!(LOCAL_MASK + group <= NEXT_MASK && NEXT_MASK + group <= SUM_MASK);
    assert!(SUM_MASK + MASK_COEFFS * D <= stride);
    assert!(LOCAL_MASK % group == 0 && NEXT_MASK % group == 0 && SUM_MASK % (MASK_COEFFS * D) == 0);
    let mut tag = Vec::new();
    for x in [
        WIDTH,
        stride,
        HEAD,
        TAIL,
        LOCAL_MASK,
        NEXT_MASK,
        SUM_MASK,
        MASK_COEFFS,
        D,
        group,
        P_K,
    ] {
        tag.extend((x as u64).to_le_bytes());
    }
    for i in 0..96 {
        tag.extend(CARRY_BIASES[i].to_le_bytes());
        tag.push(u8::try_from(CARRY_OFFSETS[i + 1] - CARRY_OFFSETS[i]).unwrap());
    }
    tag
}

/// One account, 512 rows: word-boundary markers on curve rows, all-zero idle rows after the endpoint.
fn check_table(air: &StackAir) -> usize {
    let width = air.prep.width();
    assert_eq!((air.accounts, air.prep.height(), width), (1, ROWS, PW));
    let mut markers = 0;
    for (t, row) in air.prep.values.chunks_exact(width).enumerate() {
        if t > ENDROW {
            assert!(row.iter().all(|x| *x == Val::ZERO), "idle row {t} not zero");
        } else if t >= CURVE0 {
            let yes = t < ENDROW && (t - CURVE0) % 7 == 6;
            assert_eq!(row[P_K], Val::from_bool(yes), "marker at row {t}");
            markers += usize::from(yes);
        }
    }
    assert_eq!(markers, 9);
    markers
}
