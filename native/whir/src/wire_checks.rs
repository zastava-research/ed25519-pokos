use super::*;

pub(super) fn exercise(public: &Instance<'_>, proof: &mut BooleanProof) -> serde_json::Value {
    // Drop exactly the values recoverable from the terminal consistency identities.
    let before = bincode::serialized_size(proof).unwrap();
    let mut total_elements = 0;
    let mut total_rows = 0;
    let b = &mut proof.opening.base_case;
    for opening in core::iter::once(&mut b.fresh_main_openings)
        .chain(b.mask_openings.iter_mut().map(|pair| &mut pair.fresh))
    {
        total_rows += opening.rows.len();
        total_elements += opening.rows.iter().map(Vec::len).sum::<usize>();
        opening.rows.clear();
    }
    let bytes = bincode::serialize(proof).unwrap();
    assert_eq!(
        before - bytes.len() as u64,
        (total_elements * D * 4 + total_rows * 8) as u64
    );
    let at = Instant::now();
    assert!(public.verify(&bincode::deserialize(&bytes).unwrap()));
    let verify_ms = ms(at);
    proof.opening.base_case.blinded_randomness[0] += Challenge::ONE;
    assert!(!public.verify(proof));
    proof.opening.base_case.blinded_randomness[0] -= Challenge::ONE;
    proof.opening.base_case.mask_openings[0].carried.rows[0][0] += Challenge::ONE;
    assert!(!public.verify(proof));
    proof.opening.base_case.mask_openings[0].carried.rows[0][0] -= Challenge::ONE;
    proof.opening.base_case.mask_openings[0]
        .fresh
        .rows
        .push(vec![Challenge::ZERO]);
    assert!(!public.verify(proof));
    proof.opening.base_case.mask_openings[0].fresh.rows.clear();
    let path = &mut proof.opening.base_case.fresh_main_openings.proof;
    corrupt_fresh_path(path);
    assert!(!public.verify(proof));
    corrupt_fresh_path(&mut proof.opening.base_case.fresh_main_openings.proof);
    assert!(public.verify(proof));
    serde_json::json!({"explicit_bytes":before,"implicit_bytes":bytes.len(),"erased_rows":total_rows,
        "erased_extension_elements":total_elements,"implicit_verify_ms":verify_ms,
        "changed_blind_carried_mixed_format_and_path_rejected":true,
        "implicit_sha256":format!("{:x}",sha2::Sha256::digest(&bytes))})
}

fn corrupt_fresh_path(proof: &mut <Tree as p3_commit::Mmcs<Val>>::MultiProof) {
    proof.1.sibling_hashes[0][0] ^= 1;
}
