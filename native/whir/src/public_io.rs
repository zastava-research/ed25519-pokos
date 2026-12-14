// Report the terminal IOP estimator for this WHIR profile.
use super::*;

pub(super) fn diagnostic(engine: &Engine) -> serde_json::Value {
    let report = engine.config.hiding_base_case_security_report();
    let source = &report.source;
    serde_json::json!({
        "scope": "heterogeneous terminal IOP only",
        "source_domain": source.domain_size,
        "source_message": source.message_len,
        "source_randomness": source.randomness_len,
        "source_queries": source.effective_queries,
        "mask_queries": engine.config.mask_queries(),
        "gamma": report.gamma_round.combined,
        "query": report.query_round.before_pow,
        "rbr": report.round_by_round
    })
}
