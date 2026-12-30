# Prior-art and source provenance / 来源及公开查重记录

The canonical ID is the sole active identifier for a model or correction. Original source labels (e.g. a contest and question number, article formula nickname) are retained as source labels, not alternate repository numbering.

The first 244 main entries and 14 corrections retain exactly their primary URL, official-solution URL (where applicable), topic, result scope, and historical prior-review association. [Source lock](HISTORICAL_SOURCE_LOCK.csv) records the historical evidence digests keyed by current IDs; [source catalog](../CATALOG.csv) supplies the exact source-specific proposition descriptions and current Lean paths. The old raw screening documents, logs, source artifacts, and original proof bytes are preserved separately in the owner's original archive. The provenance digests document what was previously checked, not a new screening in this migration.

## Scope of screening

The prior reviews used source-specific statements and assumptions, checked related stronger/equivalent public Lean statements, and excluded candidates where established coverage was found. Search corpus included Mathlib, Physlib and PhyslibAlpha, Englib, Lean4PHYS, FormalScience, QuantumLean-Bench, miniF2F, ProofNet, compfiles, the Lean Workbook and its Plus dataset, ATLAS (PhyslibExt and WantedExt), and the existing mathematical and physical catalogues. Historical source-review snapshots through N0244 include Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b, Physlib 2fd49f9c6e67515d2f5cb3c760a4374ffb4fd429, Englib 6422d04391face52323d3e211e4766f60bc4eeef, Lean4PHYS cae90192085dda428a47af46766f7c738d9624f2, FormalScience 89b1e0ee60a346039107279dd109d00dfe8e8252, QuantumLean-Bench dac8c9da3ccdbb0319b8e9dc76b94c11f7dcf39b, miniF2F 5746b7d6c47855ce1294bed87329618ff7f1bc31, ProofNet 509ad79710ed4f46ff5c282ed5640c1aa9ac3f30, compfiles 3bea83daec5469bae39cb4db5e2b2143347548c2, ATLAS bbef716f89863df0205ca6a4cbb8512e5c894d09.

That screening checked bounded literal/synonym searches and publicly indexed source statements; direct statement matches were manually inspected where available. A standard general law or elementary algebra used as a helper is not itself novel. Unindexed, private, differently phrased, or subsequently published equivalents may exist. This renumbering does not strengthen the historical novelty assessment or claim worldwide priority.

## Selected documented exclusions retained for future screening

- Hashin–Shtrikman candidate was excluded in favor of a distinct source-specific effective-mass result. General Stefan–Boltzmann relation, standard linear RTD calibration, conductor stretching resistance, standard series-parallel networks and repeated tension/rotation/field-symmetry examples were identified as prior coverage or overlap.
- Previously documented Kubelka–Munk recurrence, Maxwell–Garnett or Maxwell–Eucken against Hamilton–Crosser overlap, generic Stokes–Einstein, BET and Langmuir formalizations, casting modulus scale/time monotonicity, generic center-of-mass theorem, and straight-segment proper time were excluded as duplicate or not sufficiently distinct. Only source-specific consequences not directly covered were retained.
- For AAPT 2014, Q27 generic point-mass radial acceleration and uniform sphere potential, Q37 generic rmsSpeed_eq, Q21/Q31/Q33/Q39/Q42/Q47 repeated earlier model forms, and elementary Q02 average were rejected/replaced; no claim is made that omitted candidates lack solutions. Potential ambiguity Q26 not promoted to correction. The final accepted source labels appear in the catalog, not preliminary drafts.
- Van Genuchten retention, publicly formalized LeanBET, and Englib Stokes capture threshold were treated conservatively as established coverage.
- Generic Beer–Lambert attenuation threshold alone was excluded when a related source-specific P–I model was retained. The generic result is not counted a second time.
- Source claims with restricted physical conditions remain conditional; this is not empirical confirmation, regulation advice, or real-world engineering certification.

For any new candidate, search source labels, formula synonyms, mathematical content, prior catalogued deductions, published public Lean and related stronger statements. Document exclusions separately; do not generate a second ID for an existing equivalent. Review source fidelity independently before assigning the next main ID.

## Historical migration audit

Renumbering uses a private one-to-one mapping and exact inverse byte comparison after removing namespace delimiters and 11 additional non-semantic axiom-print commands. It does not edit mathematical hypotheses, statements, definitions or proof bodies. Migration verification logs were freshly generated compiler output, not rewritten historical logs. See [verification](../Verification/README.md) and [QA](../QualityAudit/README.md).

## Current additions

[Source fidelity and bounded public prior-art review for N0245–N0264](N0245_N0264.md) documents the new source-specific statements, pinned public search snapshots, nearby cases and exclusions. These 20 new main IDs use the existing canonical numbering and preserve the original 244 main and 14 correction sources exactly.

[Source fidelity and bounded public prior-art review for N0265–N0284](N0265_N0284.md) documents 20 further unique source-specific conditional models, exclusions and refreshed public corpus comparisons. The earlier 264 main and 14 correction sources are retained exactly.

[Source fidelity and bounded public prior-art review for N0285–N0304](N0285_N0304.md) documents 20 further conditional mathematical models, current actual public math/physics search snapshots and conservative exclusions. Earlier 284 main models and 14 independent correction sources and their logs remain exact.

[Source fidelity and bounded public prior-art review for N0305–N0324](N0305_N0324.md) documents 20 further source-specific conditional models, refreshed corpus comparisons and conservative exclusions. Earlier 304 main and 14 correction sources and logs remain exact.

[Source fidelity and bounded public-prior-art review for N0325–N0344](N0325_N0344.md) documents 20 conditional source-specific models, refreshed exact current corpus scans, and conservative exclusions including the overlapping Fox draft. Earlier 324 main and 14 correction source/log bytes remain exact.

[Source fidelity and bounded public-prior-art review for N0345–N0364](N0345_N0364.md) documents 20 further conditional source-specific models, refreshed exact public corpora, and conservative exclusions including N0130 capacitor-bridge and existing Englib Hall–Petch. Earlier 344 main and 14 corrections retain exact source and active log bytes with fresh independent Linux replay of all named theorem reports.

[Source fidelity and bounded public-prior-art review for N0365–N0384](N0365_N0384.md) documents 20 further conditional source-specific models, refreshed exact public corpora and conservative exclusions including N0293 Schlick and N0294 Oren–Nayar. Earlier 364 main and 14 corrections retain exact source and active log bytes with fresh independent Linux replay of all named theorem reports.

[Source fidelity and bounded public-prior-art review for N0385–N0400](N0385_N0400.md) documents the final 16 conditional source-specific models, exact public corpus screening and conservative exclusions. Earlier 384 main and 14 corrections retain exact source and active log bytes with fresh independent Linux replay of all named theorem reports.
