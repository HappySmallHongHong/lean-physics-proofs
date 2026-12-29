# Release and recovery checklist / 批次发布与恢复清单

The committed source files and their checked digests are the source of truth; batch numbers and totals are derived from them rather than target counts.

| Gate | Required evidence |
|---|---|
| Select | Unique source-specific target, primary citation, scope and category; compare existing catalogue, prior exclusions, and public Lean corpora (local first pass: `python3 search_catalog.py <term>`) |
| Prove | Independent Lean source; actual strict compiler exit code 0; principal declaration dependencies audited |
| Review | Independent source/statement and screening review; exact SHA-256 of checked source; unresolved overlaps excluded or replaced |
| Integrate | Aggregate import covers every accepted module; `lake build` succeeds with pinned toolchain and manifest |
| Index | Update batch README, source/screen/exclusion records, verification log, independent review, main catalogue, and separate errata |
| Validate catalogue | `python3 check_catalog.py`; reconcile category totals and qualifying count |
| Publish | Commit exact reviewed bytes on a dedicated integration branch; compare downloaded branch archive against local intended files before opening/merging a pull request to main; never push a partial catalogue to main |
| Verify remote | Check GitHub Actions for that exact commit; record success or pending/failure accurately |
| Back up | Keep full source archive, SHA-256 and release commit identifier locally; exclude build caches, raw source PDFs, private materials and credentials |
| Continue | Use published checked baseline and the catalogue to select the next batch; distinguish incomplete drafts and reserves from accepted modules |

## Recovery

Recover from the exact public commit or verified local source archive. Check the archive hash before extracting, restore the pinned dependencies, then run the catalogue guard and full build. If a later check discovers an overlapping target or incorrect source correspondence, label the historical record and document the correction or replacement instead of silently inflating the count or rewriting historical evidence. Never count a candidate merely because its draft exists.

## Reproduction

See the pinned `lean-toolchain`, `lake-manifest.json`, and root README. Typical commands in a clean checkout:

```bash
lake exe cache get Mathlib.Tactic
lake build
python3 check_catalog.py
lake env lean -DwarningAsError=true path/to/Module.lean
```

Inspect the relevant batch verification file for the stored SHA-256 and dependency report. Tests check the formal statement; source review and empirical/mathematical interpretation remain separate tasks.

中文：每批发布前检查来源、查重、严格编译、独立轻审、总清单、远端完整性、CI 与本地可恢复备份；失败项保留记录但不冒充完成。

Batch06 checklist addition: audit every named substantive theorem with explicit print axioms; separate source-local physical-scope clarifications and sign errors from counted main models; exact source-index verification and independent light review precede public merge.

Batch07: require physical domain and equation-specific conventions (e.g. logarithm base, actual bracket exponent, branch poles), identify related stronger or supporting public Lean lemmas, and distinguish exact numeric proof from rounded multiple-choice answers. Source-local typos and linked explanation clarifications are separately labeled.

Batch08: visually check dimensions and diagrams, link minor source-local observations without double counting, and distinguish public generic model relations from the specific certified numerical enclosure.

Batch09: a direct earlier overlap found during independent review is excluded before final lock; reverify replacement, aggregate, catalog, topic index, source correspondence and full project. Keep excluded draft separate from accepted counts and public tree.

Batch10: distinguish a source-specific combined nonlinear deduction from already formalized generic threshold or model relations; keep numerical source-local arithmetic observations linked without double count. B10 is based on the verified B09 archive, not represented as public until both releases are verified sequentially.

Batch11: every named theorem/helper gets direct kernel axiom output; retain nondegenerate arithmetic witnesses and explicitly distinguish domain-limited physical interpretation from algebraic extension, exact symbolics from approximate numbers, and necessary relations from existence. Conservative prior-art overlaps excluded before final.

Batch12: keep a durable locked stage before costly aggregate verification, exact primary page/equation anchors and any arithmetic-versus-reciprocal symmetry caveat. Separate signed-component ambiguity from multiple-choice magnitude validity; 20 main versus one separate correction. Actual whole-build result and hosted status are distinct.

Batch13: preserve reviewed exact sources and full source-lock checksums, conservative exclusions of direct public overlap, explicit model fields and assumptions, source-local ambiguities distinguished from errors; compare independent strict replays and actual aggregate build before publication.
