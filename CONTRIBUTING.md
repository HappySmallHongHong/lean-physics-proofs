# Contributing / 贡献规范

This is a student-led, AI-assisted learning repository. Contributions should be small, source-faithful, independently checkable, and honestly described. We welcome corrections to source correspondence and proof details.

## Acceptance checklist

Physical laws and material parameters must be stated as modeling hypotheses, with units, validity conditions, and any approximation explicit. A mechanically verified deduction is not an empirical validation of the law or model. Avoid safety-critical and weapon-oriented applications.

1. Record an accessible primary source, edition, page/problem/theorem identifier, and precisely which statement is being formalized. Give any extra modeling assumptions or restricted scope explicitly. State whether full theorem, special case, consequence, or correction.
2. Consult [CATALOG.csv](CATALOG.csv) and the [prior-art record](Provenance/PRIOR_ART.md) before drafting. Search by mathematical content, source URL, alternate titles, notation, and authors, not merely module names. Also search the relevant public Lean libraries, datasets, and unfinished declarations. Record search scope, versions, and exclusions. Use `python3 search_catalog.py "author or source phrase"` for a first-pass search of catalogue rows and source/exclusion documents. A different name or syntactic restatement does not make a duplicate new. Bounded public searches do not establish first-ever priority.
3. Write an independent Lean formulation and proof. Never introduce a new global axiom or leave an admitted proof. Hypotheses and structure fields used to study an axiomatic theory are permitted when explicitly stated. Include `#print axioms` for the principal results. Preserve original sources' attribution and licenses; do not include copyrighted PDFs, large source excerpts, or downloaded comparison datasets.
4. In the pinned environment, run `lake env lean -DwarningAsError=true path/to/Module.lean` and verify the printed dependencies. Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms are permitted. A successful build is necessary but does not by itself verify source correspondence or novelty.
5. Have another reviewer check the statement, hypothesis and scope, source reference and public screening, and the exact checked file hash. Do not count an unfinished or overlapping candidate to meet a target.
6. Use the [release checklist](RELEASE_CHECKLIST.md) to update the aggregate imports, source and exclusion records, catalogue, and verification evidence. Local corrections belong in the separate errata index and are not extra main modules.

## Reporting a possible error

Provide the original source and page, the particular claim, the problem with it (including a counterexample if available), and the smallest valid correction. Distinguish a typographical slip from a false theorem, a proof gap, a modeling assumption, or a problem in our Lean encoding. Do not suggest that a whole paper is false based on a local issue. A revised claim should have a rigorous Lean companion or an explicitly identified mathematical argument.

## Rights and attribution

The repository's Apache-2.0 license applies to original contributions covered by that license, not to external papers, problems, images, or source datasets. Credit the original authors and link to the source. Do not present AI-assisted work as independently human-authored or peer-reviewed.

中文：先查源和查重，再形式化、严格编译、核对公理及独立轻审，最后更新总清单和复现记录。只计入已完成且通过有界公开查重的独立主项；勘误另列。

## Topic navigation / 学科分类

After adding a catalogue entry, assign its primary subject in `Topics/assignments.csv`, run `python3 generate_topics.py .` and `python3 generate_topics.py . --check`. Every actual Lean file has exactly one subject; distinguish main models from correction companions.

## Canonical identifiers

Choose the next unused N identifier from the catalogue only after source review and strict compile. Model paths are PhysicsPilot/Range0001_0050/N0001.lean and the namespace matches the path. Corrections use PhysicsPilot/Corrections/C0001.lean independently. Current verification paths must use the same group and identifier. Do not introduce a second browsing number or renumber existing accepted models.
