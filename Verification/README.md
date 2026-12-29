# 当前编号核验 / Current numbered verification

The 244 main models and 14 correction modules were freshly compiled from their numbered source files, with Lean 4.19.0 (commit 6caaee842e94) and pinned Mathlib (c44e0c8ee63ca166450922a373c7409c5d26b00b). Every per-ID log is actual compiler output from a clean isolated object directory, with the exact source SHA and EXIT=0. The full numbered aggregate imports all 258 freshly compiled modules and also compiled successfully. This local run used direct Lean compiler invocations with the pinned mathlib dependency cache; the hosted workflow reproduces the aggregate via Lake and rechecks the individual modules.

- [Canonical catalog](../CATALOG.csv)
- [Actual aggregate compile log](AGGREGATE.log)
- [Actual supplementary QA log](../QualityAudit/EXTRA_AXIOMS.log)
- [All log hashes](MANIFEST.sha256)
- [Named theorem inventory](../QualityAudit/AXIOM_INVENTORY.csv)

All 535 named theorem reports: 534 standard-only, 1 axiom-free. This includes the 11 additional non-semantic print statements for pre-existing helper theorems. The supplemental seven reports are repeat checks; neither helper audits nor corrections increase the main count. No nonstandard axiom dependency and no warning or error in the successful proof compiler outputs.

Run the catalogue and recorded-verification checkers to cross-check current logs and hashes. The compiler emits long axiom dependency lists across line breaks; our parser validates multiline output without skipping declarations or modifying raw compiler logs.

