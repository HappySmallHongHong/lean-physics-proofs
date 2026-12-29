# Numbered release checklist / 发布与恢复清单

1. Start from actual accepted main. Maintain one canonical main sequence, ascending from N0001; corrections use C identifiers and do not count. Group main files by ranges of 50; retain exact previous IDs.
2. Check primary source, assumptions, definition coverage and source-provenance digest; screen related public Lean, source labels and equivalent mathematical statements. Reject overlapping candidates.
3. Compile every new or migrated file in pinned Lean/Mathlib with warnings treated as errors. Check the exact resulting axiom reports, including helper declarations; no placeholder outputs or historical log rewrites.
4. Regenerate the aggregate, source hashes, strict current logs and manifest, QA inventory, topic assignments and all browsing indexes. Verify python3 check_catalog.py, python3 generate_topics.py . --check, python3 generate_numbered.py --check, python3 check_verification.py, and bash check.sh against the project.
5. Confirm source statements, hypotheses and proof body are unchanged in any naming-only migration by an exact reversible comparison. Store original immutable materials separately. Run the full aggregate and individual checks on actual new sources. Independently inspect exact branch archive, then merge without history rewrite; verify actual main and hosted CI.
6. Count only completed unique main models. At 400, stop adding physics models and write a detailed handover report.

No empirical validation or global-first claim. Corrections and helper theorems are not additional main items.
