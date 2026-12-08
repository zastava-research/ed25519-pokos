use p3_security::{
    fri::FriRegime,
    grinding::GrindingSites,
    report::{Regime, RegimeReport},
    shape::{InstanceShape, StarkAirParams},
    stark::{conjectured_security_report, proven_security_report},
};

#[derive(Clone, Copy)]
struct Profile {
    queries: usize,
    log_blowup: usize,
    grinding_per_fri_stage: usize,
    extension_modulus_bits: usize,
    collision_bits: usize,
}

struct Circuit {
    name: &'static str,
    log_trace_length: usize,
    constraints: usize,
    max_degree: usize,
    quotient_chunks: usize,
    batched_functions: usize,
}

fn display(queries: usize, relation: &str, layout: &str, model: &str, report: &RegimeReport) {
    let m = match report.regime {
        Regime::ListDecoding { m } => m.to_string(),
        _ => "-".to_owned(),
    };
    let term = report.binding();
    println!(
        "Q{queries}\t{relation}\t{layout}\t{model}\t{m}\t{}\t{:.2}",
        term.label,
        term.bits.bits()
    );
}

fn plonky3(profile: Profile, relation: &str, circuit: Circuit) {
    let fri = FriRegime {
        log_blowup: profile.log_blowup,
        num_queries: profile.queries,
        log_final_poly_len: 0,
        max_log_arity: 1,
        commit_pow_bits: profile.grinding_per_fri_stage,
        query_pow_bits: profile.grinding_per_fri_stage,
    };
    // Each shape comes from symbolic evaluation of the corresponding seed relation and layout.
    let air = StarkAirParams {
        num_constraints: circuit.constraints,
        max_constraint_degree: circuit.max_degree,
        num_quotient_chunks: circuit.quotient_chunks,
        max_combo: 2,
    };
    let instance = InstanceShape {
        log_trace_length: circuit.log_trace_length,
        modulus_bits: profile.extension_modulus_bits,
        collision_resistance: profile.collision_bits,
        num_batched_functions: circuit.batched_functions,
    };
    let proven = proven_security_report(&fri, &air, &instance, &[], &GrindingSites::NONE);
    let random_words =
        conjectured_security_report(&fri, &air, &instance, &[], &GrindingSites::NONE);
    display(
        profile.queries,
        relation,
        circuit.name,
        "unique-decoding",
        &proven.udr,
    );
    display(
        profile.queries,
        relation,
        circuit.name,
        "list-decoding",
        proven.ldr.as_ref().expect("LDR for this profile"),
    );
    display(
        profile.queries,
        relation,
        circuit.name,
        "random-words",
        &random_words,
    );
}

fn main() {
    println!(
        "Plonky3 classical estimates\nprofile\trelation\tlayout\tmodel\tm\tbinding term\tbits"
    );
    plonky3(
        Profile {
            queries: 32,
            log_blowup: 3,
            grinding_per_fri_stage: 16,
            extension_modulus_bits: 123,
            collision_bits: 128,
        },
        "committed-root",
        Circuit {
            name: "reflected-packed",
            log_trace_length: 10,
            constraints: 5_829,
            max_degree: 4,
            quotient_chunks: 8,
            batched_functions: 3_462,
        },
    );
    let q144 = Profile {
        queries: 144,
        log_blowup: 4,
        grinding_per_fri_stage: 0,
        extension_modulus_bits: 247,
        collision_bits: 256,
    };
    // For both relations each Q144 layout has 512 original rows. The hiding PCS
    // doubles the height. All ten symbolic AIRs have degree four and eight chunks.
    let layouts = [
        ("rfc8032", "complete-edwards", 7_131, 6_658),
        ("rfc8032", "torsion-coset", 6_715, 5_120),
        ("rfc8032", "reflected", 6_715, 5_120),
        ("rfc8032", "complete-edwards-packed", 4_986, 4_688),
        ("rfc8032", "reflected-packed", 4_501, 3_536),
        ("committed-root", "complete-edwards", 9_515, 6_664),
        ("committed-root", "torsion-coset", 9_099, 5_126),
        ("committed-root", "reflected", 9_099, 5_126),
        ("committed-root", "complete-edwards-packed", 6_314, 4_694),
        ("committed-root", "reflected-packed", 5_829, 3_542),
    ];
    for (relation, name, constraints, batched_functions) in layouts {
        let circuit = Circuit {
            name,
            log_trace_length: 10,
            constraints,
            max_degree: 4,
            quotient_chunks: 8,
            batched_functions,
        };
        plonky3(q144, relation, circuit);
    }

    // Idealized independent queries with a fixed agreement fraction.
    let rate = 1.0_f64 / 8.0;
    let queries = 116;
    println!("\nBinius64 query-only reference exponents\nqueries\tagreement model\tbits");
    for (model, agreement) in [
        ("unique-decoding", (1.0 + rate) / 2.0),
        ("Johnson-limit", rate.sqrt()),
        ("capacity-limit", rate),
    ] {
        println!(
            "{queries}\t{model}\t{:.2}",
            -f64::from(queries) * agreement.log2()
        );
    }
}
