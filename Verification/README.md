# 当前编号核验 / Current numbered verification

The 264 main models and 14 separate correction modules were compiled freshly from the exact numbered sources in a clean isolated object directory. Lean 4.19.0 (commit 6caaee842e94), pinned Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The 258 previously accepted module logs exactly reproduce their earlier compiler output; the 20 new modules and all of their 50 named theorem reports are newly generated. The full aggregate imports all 278 freshly compiled modules; additional public helper audit was also executed. This local run uses direct Lean invocation with the pinned dependency cache; the hosted workflow reproduces the aggregate via Lake and checks individual modules.

- [Canonical catalog](../CATALOG.csv)
- [Actual aggregate compile log](AGGREGATE.log)
- [Actual supplementary QA log](../QualityAudit/EXTRA_AXIOMS.log)
- [All log hashes](MANIFEST.sha256)
- [Named theorem inventory](../QualityAudit/AXIOM_INVENTORY.csv)
- [Source and public-prior-art review](../Provenance/N0245_N0264.md)

All 585 named theorem reports: 584 standard-only, 1 axiom-free. The supplementary seven reports repeat previously counted helper checks. Neither a helper declaration nor a correction increases the main count. No warning or error, no nonstandard axiom. Conditional proof validation, not empirical confirmation.

The Python checker validates exact declaration coverage, multiline axiom lists, source and log SHA-256, aggregate hash, and inventory. Hosted CI is the subsequent acceptance step.
