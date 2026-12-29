# Lean Physics Proofs

[**物理lean形式化建模 · 编号目录 / Numbered index**](编号目录.md) · [下载编号文件夹](编号文件夹.zip) · 1-50 · 51-100 · …

**A student-led AI-assisted learning experiment / 学生发起的 AI 辅助物理形式化学习尝试**

This project encodes source-specific physics exercises in Lean 4 and checks the mathematical deductions **conditional on an explicit idealized physical model**. It does not prove empirical physics laws from pure logic, experimentally validate the models, or claim a global first formalization. Sources are attributed; only independently authored formal statements and proofs are included, not source exam scans or solutions.

首批选择美国物理教师协会 AAPT 2025 PhysicsBowl 的4个公开问题，并对官方解答中的2个局部问题单独验证。定理不从纯数学推出物理规律本身，而是把理想条件、守恒定律、动力学关系写成明确假设，验证推导与计算。公开查重有范围限制，不宣称全球首次；物理原理的现实适用性仍需要实验与专业审核。

## 学科导航 / Browse by subject

[物理分类总表 / Subject index](Topics/README.md) · [机器可读主题总表 / Topic CSV](Topics/TOPICS.csv)

- [力学与流体 / Mechanics & fluids](Topics/README.md#mechanics-fluids)
- [振动与波动 / Oscillations & waves](Topics/README.md#waves)
- [热学、热力学与传热 / Thermodynamics](Topics/README.md#thermodynamics)
- [电磁学与电路 / Electromagnetism & circuits](Topics/README.md#electromagnetism)
- [光学与成像 / Optics & imaging](Topics/README.md#optics-imaging)
- [测量与误差 / Measurement](Topics/README.md#measurement)

按学科主题找代码；原始竞赛/期刊出处和批次继续保留，独立勘误不重复计入主项。源码路径和验证哈希保持不变。

## Catalogue / 总清单

[CATALOG.csv](CATALOG.csv) lists the exact question, mathematical scope, source, proof module, verification state and hash. Main exercises and source-local corrections are distinct.

| Source | Module | Conditional result |
|---|---|---|
| [2025 Q27, p.7](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=7) | [PB2025Q27](PhysicsPilot/PB2025Q27.lean) | Positive kinetic friction and return to bottom: upward acceleration magnitude is larger and travel time shorter. |
| [2025 Q29, p.7](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=7) | [PB2025Q29](PhysicsPilot/PB2025Q29.lean) | Momentum and energy laws for the fully released ideal spring yield v=5 m/s and compression 1/3 m; witness model. |
| [2025 Q34, p.8](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=8) | [PB2025Q34](PhysicsPilot/PB2025Q34.lean) | Quadrupling string density with unchanged tension, length and frequency doubles the positive standing-wave mode number: 4 to 8. |
| [2025 Q36, p.9](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=9) | [PB2025Q36](PhysicsPilot/PB2025Q36.lean) | Derive translational share I/(I+MR²) from the nonzero tangential impulse model. |
| [2025 solution Q28, p.2](https://aapt.org/Programs/PhysicsBowl/upload/PB25-Answers-solutions_v2.pdf#page=2) | [PB2025Q28Erratum](PhysicsPilot/PB2025Q28Erratum.lean) | Floating fraction unchanged; buoyant force rises by 10% during the stated steady upward acceleration. |
| [2025 solution Q42, p.3](https://aapt.org/Programs/PhysicsBowl/upload/PB25-Answers-solutions_v2.pdf#page=3) | [PB2025Q42Erratum](PhysicsPilot/PB2025Q42Erratum.lean) | Right-handed cross-product sign corrected: (−y)×(+x)=+z. Correct answer unchanged. |

[ERRATA.md](ERRATA.md) distinguishes these independently checked local observations from confirmed official corrigenda; neither correction is counted as a new physics result.

## Batch 02 / 第二批

[Twenty new source-specific modules and one standalone companion](Batch02/README.md): 10 competition exercises, 10 journal model deductions. Published Hashin–Shtrikman candidate conservatively excluded because of directly covering public Lean evidence and replaced by a source-specific symmetric-spring effective-mass result. Total: 24 main modules, 3 standalone correction companions, 1 separate note linked to a main proof. No double counting.

新的维护资料：[贡献规范](CONTRIBUTING.md)、[发布与恢复清单](RELEASE_CHECKLIST.md)、总清单一致性检查 `python3 check_catalog.py`，快速查重 `python3 search_catalog.py <term>`。

## Batch 03 / 第三批

[20 more source-specific models and 2 separate correction companions](Batch03/README.md) with independent light review, strict Lean checking, bounded public-source screening and model-scope notes. Cumulative: 44 main modules, 5 standalone correction companions, and 1 separately linked note (49 actual Lean files).

## Batch 04 / 第四批

[20 more checked model deductions](Batch04/README.md) and separate local corrections. Cumulative 64 main modules and 7 standalone correction companions; the earlier linked note is retained.

## Batch 05 / 第五批

[20 additional checked source-specific model deductions](Batch05/README.md) (10 contest and 10 journals) with two separate source-local corrections. Cumulative 84 main models + 9 standalone correction companions (93 Lean source files); the earlier separately linked note remains.

## Batch 06 / 第六批

[20 additional independently sourced model deductions](Batch06/README.md) (10 contest and 10 journal studies), with two separate source-local correction companions. Cumulative 104 main models +11 standalone correction companions (115 Lean source files). The earlier linked correction note remains.

## Batch 07 / 第七批

[20 source-specific model deductions](Batch07/README.md) (10 contest and 10 journal equations), with 2 separate correction companions. Cumulative 124 main models and 13 independently counted correction companions (137 Lean source files). Prior linked observations persist; no empirical validation or global priority claimed.

## Batch 08 / 第八批

[20 additional conditional source-specific models](Batch08/README.md) (10 contest, 10 journal). Cumulative 144 main models and 13 separately counted corrections (157 Lean source files). One linked source-label observation, not separately counted.

## Batch 09 / 第九批

[20 additional conditional source-specific models](Batch09/README.md) (10 contest, 10 journal). Initial repeated Kubelka–Munk candidate excluded and replaced by a distinct optical Urbach-tail inference. Cumulative 164 main models and 13 separately counted corrections (177 Lean source files).

## Batch 10 / 第十批

[20 additional conditional source-specific models](Batch10/README.md) (10 AAPT 2017 contest contexts and 10 journal formulas). Cumulative 184 main models and 13 separately counted corrections (197 Lean source files). One linked source-local arithmetic observation; no extra correction counted.

## Batch 11 / 第十一批

[20 additional source-specific conditional model deductions](Batch11/README.md) (10 historical AAPT 2016 contest contexts, 10 journal-model consequences). Five overlapping preliminary candidates excluded; no new standalone correction counted. Cumulative 204 main models and 13 separate corrections (217 Lean source files). [Historical quality audit](QualityAudit/README.md).

## Batch 12 / 第十二批

[20 source-specific conditional deductions and one separate local sign-ambiguity companion](Batch12/README.md), 10 AAPT 2015 and 10 journal sources. Cumulative 224 main models, 14 separate corrections (238 Lean source files), strict standalone checks, independent review, and actual full local aggregate build passed.

## Batch 13 / 第十三批

[20 source-specific conditional deductions](Batch13/README.md), 10 historical AAPT 2014 models and 10 journal model consequences, no additional standalone correction. Cumulative 244 main models and 14 separate corrections (258 Lean source files). Root strict standalone replay, independent review, actual warning-as-error full local cumulative build and exact Batch13 strict replay all passed. Hosted status is recorded separately.

## Verification / 复验

Lean 4.19.0 (compiler commit 6caaee842e94) and Mathlib pinned at c44e0c8ee63ca166450922a373c7409c5d26b00b. All individual files were compiled with warnings treated as errors. The full project was successfully built locally; only standard Lean logical axioms appear in the actual audits. No `sorry`, `admit`, added global axiom or `native_decide`.

```bash
lake exe cache get Mathlib.Tactic
lake build
bash check.sh
```

- [Actual verification logs and file checksums](VERIFICATION.txt) · [Batch 02](Batch02/VERIFICATION.txt) · [Batch 03](Batch03/VERIFICATION.txt) · [Batch 04](Batch04/VERIFICATION.txt) · [Batch 05](Batch05/VERIFICATION.txt) · [Batch 06](Batch06/VERIFICATION.txt) · [Batch 07](Batch07/VERIFICATION.txt) · [Batch 08](Batch08/VERIFICATION.txt) · [Batch 09](Batch09/VERIFICATION.txt) · [Batch 10](Batch10/VERIFICATION.txt) · [Batch 11](Batch11/VERIFICATION.txt) · [Batch 12](Batch12/VERIFICATION.txt) · [Batch 13](Batch13/VERIFICATION.txt)
- [Bounded prior-art screening](PRIOR_ART.md)
- [Machine-readable screening counts](PRIOR_SCREEN.txt)
- [Independent lightweight review](LIGHT_REVIEW.md)

## Related public projects and possible next directions

- [Physlib](https://github.com/leanprover-community/physlib) merges PhysLean/HepLean and QuantumInfo, with a separate lower-review PhyslibAlpha area. Its general mathematical physics results are valuable prior art, not candidates to reimplement for novelty.
- [HepLean paper](https://doi.org/10.1016/j.cpc.2024.109457) describes high-energy physics digitalisation.
- [Lean4Physics](https://github.com/ShirleyLIYuxin/Lean4PHYS) / [ICLR 2026 paper](https://openreview.net/pdf?id=wQ2jyFz18H) includes 200 college-level physics formal problem statements; exact matches are excluded even if unfinished.
- [Englib](https://github.com/englib-community/Englib) is additional public engineering prior art; source-specific results are screened against its exact statements.
- [FormalScience](https://github.com/jmeadows17/formal-science) and [QuantumLean-Bench](https://github.com/lean-dojo/QuantumLean-Bench) provide additional public material to screen.

A further tranche should prioritize source-specific thermodynamics, optics, circuit theory, and nontrivial mathematical-physics results that have not already been directly covered by a public Lean theorem. Starting from explicit assumptions and dimension-checked models is more useful than collecting algebraic restatements of existing results.

Licensing: Apache-2.0 only to the extent the contributors hold rights to independently created contributions. Source materials are not redistributed or relicensed. See [NOTICE](NOTICE).
