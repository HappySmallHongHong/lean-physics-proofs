# 当前编号核验 / Current numbered verification

The 400 main models and 14 independent corrections were compiled freshly from exact numbered sources in isolated Linux object storage. Lean 4.19.0 (commit 6caaee842e94), pinned Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Earlier 398 active source/log byte pairs remain unchanged. The fresh Linux replay verifies all 925 earlier named reports against the existing evidence; headers and command paths are platform-dependent, not claimed byte-identical. The 16 new modules and 62 named theorem reports are actual new compiler output. The aggregate imports all 414 freshly compiled modules; the supplementary public helper audit was executed again. Hosted CI subsequently reproduces the aggregate via Lake and checks individual modules.

- [Canonical catalog](../CATALOG.csv)
- [Actual aggregate compile log](AGGREGATE.log)
- [Actual supplementary QA log](../QualityAudit/EXTRA_AXIOMS.log)
- [All log hashes](MANIFEST.sha256)
- [Named theorem inventory](../QualityAudit/AXIOM_INVENTORY.csv)
- [Source and public-prior-art review](../Provenance/N0385_N0400.md)

All 987 named theorem reports: 986 standard-only, 1 axiom-free. The supplementary seven reports repeat previously counted helper checks. No warning/error, no nonstandard axiom. Neither a helper declaration nor a correction increases the main count. Conditional proof validation, not empirical confirmation.

The Python checker validates exact declaration coverage, multiline axiom lists, source/log SHA-256, aggregate hash and inventory. Hosted CI is the subsequent acceptance step.
