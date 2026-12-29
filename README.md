# 物理lean形式化建模 / Lean Physics Models

[**编号目录 / Numbered index**](编号目录.md) · [下载编号文件夹](编号文件夹.zip) · [学科导航](Topics/README.md) · [总清单](CATALOG.csv)

**学生发起的 AI 辅助物理形式化学习尝试 / A student-led AI-assisted learning experiment.** This is not peer-reviewed work, empirical physical-law verification, safety-critical engineering advice, or a worldwide-first claim.

## 当前内容 / Contents

244 个主模型（1–244）及 14 个独立勘误（C0001–C0014，不计入主项）。总计 258 个模型或勘误 Lean 模块。每个模型的文件名、命名空间、导入路径及当前真实编译日志共用同一编号。例如 1 对应 [N0001 源码](PhysicsPilot/Range0001_0050/N0001.lean) 和 [N0001 日志](Verification/Range0001_0050/N0001.log)，主项每 50 个为一组，最后一个组目前到 244。勘误另见 [ERRATA](ERRATA.md)，不会占用主编号。

The mathematical deductions are conditional on explicit idealized physical hypotheses. Original source labels and source URLs remain attached to each ID; the statements, hypotheses and proof bodies have not been changed during renumbering.

## Browse

- [1–244 numbered index](编号目录.md)
- [Subject classification](Topics/README.md) and [machine-readable topic index](Topics/TOPICS.csv)
- [Current verification](Verification/README.md) and [QA](QualityAudit/README.md)
- [Source and prior-art provenance](Provenance/PRIOR_ART.md), [historical source-lock digest index](Provenance/HISTORICAL_SOURCE_LOCK.csv)
- [Contribution instructions](CONTRIBUTING.md), [release checklist](RELEASE_CHECKLIST.md)

## Reproduce

Pinned Lean 4.19.0 (6caaee842e94) and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

    lake exe cache get Mathlib
    lake build
    bash check.sh

The exact migration records are independently checkable by source hash, recorded compiler output and a deterministic catalog/index checker. All 535 named theorem declarations, including 11 previously separately audited helper theorems, have explicit axiom reports. Standard permitted axioms are propext, Classical.choice and Quot.sound only, or none. No new theorem is counted from helper audits.

## Rights

[Apache-2.0](LICENSE) only to the extent contributors hold rights to independently created contributions. External source papers, exam scans, recordings and comparison datasets are not redistributed or relicensed. See [NOTICE](NOTICE).

