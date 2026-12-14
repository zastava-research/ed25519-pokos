// Committed-root relation (direct basis) on the salted Boolean-row WHIR protocol.
// Child of boolean.rs: reuses its Instance (prove/verify), proof type and wire checks unchanged.
use super::*;
use bincode::Options;
use sha2::Digest;

const USAGE: &str = "bits log_rate fold fixture(1..=5) [mask=N] [write=DIR] [negative] | bits log_rate fold - verify=DIR [mask=N]";

fn opt<'a>(args: &'a [String], k: &str) -> Option<&'a str> {
    args.iter().find_map(|s| s.strip_prefix(k))
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub(crate) fn run() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    assert!(args.len() >= 4, "{USAGE}");
    let profile = Settings {
        bits: args[0].parse().unwrap(),
        log_rate: args[1].parse().unwrap(),
        fold: args[2].parse().unwrap(),
        mask_rate: opt(&args[4..], "mask=").map_or(2, |s| s.parse().unwrap()),
        mask_len: 4,
    };
    if let Some(dir) = opt(&args[4..], "verify=") {
        verify_public(std::path::Path::new(dir), profile);
        return;
    }
    let fixture: usize = args[3].parse().expect(USAGE);
    let negative = args.iter().any(|a| a == "negative");

    let now = Instant::now();
    let inst = anza_instance(fixture);
    let witness_and_table_ms = ms(now);
    let air = &inst.par.air;
    let public = Instance::new(air, &inst.pis, &inst.intent, profile);
    let now = Instant::now();
    let mut proof = public.prove(inst.flat.clone(), true);
    let prove_ms = ms(now);
    let encoded = bincode::serialize(&proof).unwrap();
    let now = Instant::now();
    assert!(
        public.verify(&bincode::deserialize(&encoded).unwrap()),
        "honest proof rejected"
    );
    let verify_ms = ms(now);

    // Statement controls against the honest proof. Each changed statement is internally
    // consistent (its intent names its own key), so only the proof binding can reject it.
    let mut rej: Vec<(&str, bool)> = Vec::new();
    let check =
        |pis: &[Val], intent: &[u8]| !Instance::new(air, pis, intent, profile).verify(&proof);
    let mut cm = inst.commitment;
    cm[5] ^= 1;
    rej.push((
        "commitment_byte",
        check(&anza_public(&cm, &inst.pk), &inst.intent),
    ));
    let mut pk = inst.pk;
    pk[0] ^= 1;
    rej.push((
        "key_byte_consistent_intent",
        check(&anza_public(&inst.commitment, &pk), &expected_intent(&pk)),
    ));
    rej.push((
        "key_byte_original_intent",
        check(&anza_public(&inst.commitment, &pk), &inst.intent),
    ));
    let other = fixture % 5 + 1;
    let (_, ocm, opk) = ANZA[other - 1];
    let (ocm, opk) = (hexn::<64>(ocm), hexn::<32>(opk));
    rej.push((
        "other_fixture_statement",
        check(&anza_public(&ocm, &opk), &expected_intent(&opk)),
    ));
    rej.push((
        "other_fixture_key_only",
        check(&anza_public(&inst.commitment, &opk), &expected_intent(&opk)),
    ));
    rej.push((
        "other_fixture_commitment_only",
        check(&anza_public(&ocm, &inst.pk), &inst.intent),
    ));
    // The RFC 8032 key of the same 32 bytes (a legacy wallet's key) is a different statement.
    let rfc_key = rfc8032_key(&inst.par.c, &inst.root);
    // Fixtures 2..=5 are RFC 8032 section 7.1 seeds; match by seed, not by position.
    let rfc_published = RFC
        .iter()
        .find(|r| hex32(r.0) == inst.root)
        .map(|r| hex32(r.2));
    if let Some(published) = rfc_published {
        assert_eq!(rfc_key, published, "RFC 8032 recomputation");
    }
    assert_ne!(rfc_key, inst.pk);
    rej.push((
        "rfc8032_key_of_root",
        check(
            &anza_public(&inst.commitment, &rfc_key),
            &expected_intent(&rfc_key),
        ),
    ));
    rej.push((
        "intent_nonce_plus1",
        check(
            &inst.pis,
            &anza_intent(ANZA_RELATION, &inst.pk, 8, &[19u8; 64]),
        ),
    ));
    let mut dest = [19u8; 64];
    dest[0] ^= 1;
    rej.push((
        "intent_destination",
        check(&inst.pis, &anza_intent(ANZA_RELATION, &inst.pk, 7, &dest)),
    ));
    rej.push((
        "intent_other_relation",
        check(
            &inst.pis,
            &anza_intent(OTHER_RELATION, &inst.pk, 7, &[19u8; 64]),
        ),
    ));
    rej.push((
        "intent_other_old_key",
        check(&inst.pis, &expected_intent(&opk)),
    ));

    // Proof-body controls (as in the stock salted driver) and the compact-wire checks.
    let wire = super::wire_checks::exercise(&public, &mut proof);
    let compact = bincode::serialize(&proof).unwrap();
    proof.local[0] += Challenge::ONE;
    rej.push(("proof_local_value", !public.verify(&proof)));
    proof.local[0] -= Challenge::ONE;
    proof.next[WIDTH - 1] += Challenge::ONE;
    rej.push(("proof_next_value", !public.verify(&proof)));
    proof.next[WIDTH - 1] -= Challenge::ONE;
    proof.messages[0][2] += Challenge::ONE;
    rej.push(("proof_sumcheck_message", !public.verify(&proof)));
    proof.messages[0][2] -= Challenge::ONE;
    proof.opening.evals[0] += Challenge::ONE;
    rej.push(("proof_opening_target", !public.verify(&proof)));
    proof.opening.evals[0] -= Challenge::ONE;
    assert!(public.verify(&proof), "restored compact proof rejected");

    // Witness controls: fresh proofs of invalid traces (the prover's honesty assertion is off).
    if negative {
        let reprove = |trace: Vec<Val>| !public.verify(&public.prove(trace, false));
        let mut t = inst.flat.clone();
        t[SA] = Val::ONE - t[SA];
        rej.push(("trace_sha_state_bit", reprove(t)));
        let mut t = inst.flat.clone();
        t[40 * WIDTH + R0 + 77] = Val::ONE - t[40 * WIDTH + R0 + 77];
        rej.push(("trace_root_carrier_row40", reprove(t)));
        let p = &inst.par;
        let mut r2 = inst.root;
        r2[0] ^= 1;
        let b = build(
            &p.c,
            &p.tables,
            &p.start,
            &p.labels,
            &inst.root,
            Some(&r2),
            None,
            &p.kk,
            &p.iv,
        );
        let spliced = b.rows.iter().flatten().copied().collect::<Vec<_>>();
        let sp = anza_public(&b.commitment, &b.pk);
        let si = expected_intent(&b.pk);
        let sinst = Instance::new(air, &sp, &si, profile);
        rej.push((
            "derive_root_splice",
            !sinst.verify(&sinst.prove(spliced, false)),
        ));
    }
    let all = rej.iter().all(|(_, r)| *r);

    if let Some(dir) = opt(&args[4..], "write=") {
        let dir = std::path::Path::new(dir);
        std::fs::create_dir_all(dir).unwrap();
        let mut public_bytes = inst.commitment.to_vec();
        public_bytes.extend(inst.pk);
        std::fs::write(dir.join("public.bin"), &public_bytes).unwrap();
        std::fs::write(dir.join("intent.bin"), &inst.intent).unwrap();
        std::fs::write(dir.join("proof.bin"), &compact).unwrap();
    }
    println!(
        "{}",
        serde_json::json!({
        "experiment":"anza_committed_root_whir_boolean_salted_compact1427","relation":"anza-commit-derive-ed25519-v1 (compact 1,427-column AIR)",
        "basis":"direct (reflected windows, prime-order start)","fixture":fixture,"root":hex(&inst.root),
        "commitment":hex(&inst.commitment),"public_key":hex(&inst.pk),"rfc8032_key_of_root":hex(&rfc_key),"rfc8032_key_matches_published_vector":rfc_published.map(|k| k == rfc_key),
        "backend":"p3-whir 0.8.0 salted, Boolean-row sumcheck, public linear form","extension":D,"hash":"SHA-512","leaf_salt_elements":9,
        "requested_bits":profile.bits,"starting_log_inv_rate":profile.log_rate,"fold":profile.fold,"mask_log_inv_rate":profile.mask_rate,"pow":0,
        "height":public.h,"main_width":WIDTH,"fixed_width":air.prep.width(),"public_values":inst.pis.len(),
        "base_case":public_io::diagnostic(&public.engine),
        "witness_and_table_ms":witness_and_table_ms,"prove_ms":prove_ms,"verify_ms":verify_ms,
        "proof_bytes_explicit":encoded.len(),"proof_bytes_compact":compact.len(),
        "pcs_bytes":bincode::serialized_size(&proof.opening).unwrap(),"sumcheck_bytes":bincode::serialized_size(&proof.messages).unwrap(),
        "ood_vector_bytes":2*WIDTH*D*4,"wire":wire,
        "rejections":rej.iter().map(|(k,v)|(k.to_string(),serde_json::Value::Bool(*v))).collect::<serde_json::Map<_,_>>(),
        "all_rejected":all,"negative_witness_controls":negative,
        "proof_sha256":format!("{:x}",sha2::Sha256::digest(&compact)),"rayon_threads":std::env::var("RAYON_NUM_THREADS").ok()})
    );
    assert!(all, "a control was accepted");
}

/// Fresh-process public verifier: reads only public.bin (commitment || key), intent.bin and
/// proof.bin, rebuilds the fixed table without the witness builder, and enforces the typed
/// request policy before checking the proof. Exit 0 accept, 2 proof rejected, 3 policy, 4 decode.
fn verify_public(dir: &std::path::Path, profile: Settings) {
    let raw = std::fs::read(dir.join("public.bin")).unwrap();
    let intent = std::fs::read(dir.join("intent.bin")).unwrap();
    let path = dir.join("proof.bin");
    let len = std::fs::metadata(&path).unwrap().len();
    fn reject(code: i32, why: &str) -> ! {
        println!("{}", serde_json::json!({"accepted":false,"reason":why}));
        std::process::exit(code)
    }
    if raw.len() != 96 || len >= 16 << 20 {
        reject(3, "public input or proof length");
    }
    let pk: [u8; 32] = raw[64..].try_into().unwrap();
    if !canonical_key(&pk) || intent != expected_intent(&pk) {
        reject(3, "request policy");
    }
    let encoded = std::fs::read(path).unwrap();
    let now = Instant::now();
    let air = anza_parameters().air;
    let setup_ms = ms(now);
    let pis: Vec<Val> = raw.iter().map(|&b| Val::from_u64(b as u64)).collect();
    let public = Instance::new(&air, &pis, &intent, profile);
    let now = Instant::now();
    let proof: BooleanProof = match bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(16 << 20)
        .reject_trailing_bytes()
        .deserialize(&encoded)
    {
        Ok(p) => p,
        Err(_) => reject(4, "decode"),
    };
    let accepted = public.verify(&proof);
    let verify_ms = ms(now);
    println!(
        "{}",
        serde_json::json!({"accepted":accepted,"public_sha256":format!("{:x}",sha2::Sha256::digest(&raw)),
        "proof_sha256":format!("{:x}",sha2::Sha256::digest(&encoded)),"public_setup_ms":setup_ms,"decode_and_verify_ms":verify_ms})
    );
    std::process::exit(if accepted { 0 } else { 2 });
}
