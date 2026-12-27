# B01–B10 retrospective quality audit / 质量复审

Baseline: B10 public main `aa044563fbd4ceade9bd7a8dd962ea062e541215`, full verified archive SHA-256 `8f444b76e3850eb162353264f0c01ab46a5d7c93f022eccbe15d550244bde06e`. This is a student-led, AI-assisted educational code collection. This audit does not add a physics result or claim scientific validation or global priority.

The initial retrospective audit checked 197 source hashes and aggregate imports, catalog records and 422 archived direct named theorem reports; 433 named theorems/lemmas were inventoried. Twenty selected models were reviewed for source fidelity, domain and conclusion strength. The independent arithmetic probes are numerical sanity tests, not kernel proofs. See [SEMANTIC_REVIEW.md](SEMANTIC_REVIEW.md), [STATIC_SUMMARY.txt](STATIC_SUMMARY.txt), [STATIC_INVENTORY.csv](STATIC_INVENTORY.csv) and [SANITY_PROBES.actual.log](SANITY_PROBES.actual.log).

## Direct helper reporting gap

Eleven direct reports were missing (7 public, 4 private). The archived direct reports are standard-only, but indirect source-level use is not a computed dependency graph. The original proposal is retained as a historical, unexecuted external audit. The reproducible [run_missing_helpers.py](run_missing_helpers.py) inserts only `#print axioms` lines before the corresponding namespace end in isolated temporary copies of five exact SHA-pinned archives. It checks original bytes, reversibility of insertion, compiler exits, warning/error absence and allowed kernel dependencies. Run with the pinned Lean 4.19 environment and exact Mathlib manifest:

```sh
python QualityAudit/run_missing_helpers.py . /tmp/physics-helper-audit.log
```

The preparation-only log remains a historical checkpoint. The subsequent **actual strict run succeeded on all five temporary copies (exit 0): 11/11 new direct reports, all exclusively `propext, Classical.choice, Quot.sound`**, no warnings/errors, and no `sorryAx`. The private helpers were inspected from inside their original namespace; their displayed temporary names are intentionally not claimed as exported names. See [HELPER_AUDITS.actual.log](HELPER_AUDITS.actual.log). Combined with 422 historical direct reports, all 433 inventoried theorem/lemma names now have direct report evidence; the 422 reports were not individually recomputed during this follow-up. The official compiler reported Lean 4.19.0 commit 6caaee842e94; all nine dependency git revisions matched the project manifest, and official cache successfully downloaded and decompressed 6641/6641 entries. No full library rebuild was repeated for this audit.

## Catalog wording only

- PB2022Q30: arithmetic formula applies on a wider mathematical domain; physical path lengths are nonnegative, as in the exam.
- PhotoCompensationNonrect: given the stipulated smaller root and assumptions, the formula is necessary. This does not prove existence or sufficiency.

No historical Lean source or previous verification record is modified. The generated topic navigation reflects catalog wording only. Counts remain 184 main models and 13 separately counted corrections.
