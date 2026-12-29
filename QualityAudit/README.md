# Current numbered QA / 当前质量核验

The original proof/evidence history is retained in the owner's original archive; this directory contains current, freshly executed audit material only.

- [All current named theorem axiom reports](AXIOM_INVENTORY.csv)
- [Extra named helper audit source](ExtraAxiomAudit.lean) and [actual output](EXTRA_AXIOMS.log)
- [Aggregate and per-model verification](../Verification/README.md)
- [Source provenance](../Provenance/PRIOR_ART.md)

The current namespace and import migration was checked by an exact reversible source comparison: replacing the two namespace delimiter names and removing the 11 newly added non-semantic print commands yields the original complete source bytes. No mathematical definition, hypothesis, theorem statement or proof body changes. All 258 model/correction sources have new unique IDs; the aggregate imports all 258. Four private pre-existing helpers are audited inside their original namespace body; the seven supplementary public helper checks are independently executed again after compiling the numbered aggregate.

The proof count is 244 main models and 14 independent corrections. Axiomatic dependency validation is limited to standard Lean logical axioms and is not experimental validation or worldwide novelty certification.
