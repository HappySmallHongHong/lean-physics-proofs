# 物理lean形式化建模 / Lean Physics Models

[**编号目录 / Numbered index**](编号目录.md) · [下载编号文件夹](编号文件夹.zip) · [学科导航](Topics/README.md) · [总清单](CATALOG.csv)

**学生发起的 AI 辅助物理形式化学习尝试 / A student-led AI-assisted learning experiment.** This is not peer-reviewed work, empirical physical-law verification, safety-critical engineering advice, or a worldwide-first claim.

## 当前内容 / Contents

400 个主模型（1–400）及 14 个独立勘误（C0001–C0014，不计入主项）。总计 414 个模型或勘误 Lean 模块。每个模型的文件名、命名空间、导入路径及当前真实编译日志共用同一编号。例如 1 对应 [N0001 源码](PhysicsPilot/Range0001_0050/N0001.lean) 和 [N0001 日志](Verification/Range0001_0050/N0001.log)，主项每 50 个为一组，最后一个组目前到 400。勘误另见 [ERRATA](ERRATA.md)，不会占用主编号。

The mathematical deductions are conditional on explicit idealized physical hypotheses. Original source labels and source URLs remain attached to each ID; The earlier 384 main models and 14 corrections remain byte-identical; the 16 new entries have distinct source-specific conditional statements.

## Browse

- [1–400 numbered index](编号目录.md)
- [Subject classification](Topics/README.md) and [machine-readable topic index](Topics/TOPICS.csv)
- [Current verification](Verification/README.md) and [QA](QualityAudit/README.md)
- [Source and prior-art provenance](Provenance/PRIOR_ART.md), [historical source-lock digest index](Provenance/HISTORICAL_SOURCE_LOCK.csv), [N0245–N0264 source review](Provenance/N0245_N0264.md), [N0265–N0284 source review](Provenance/N0265_N0284.md), [N0285–N0304 source review](Provenance/N0285_N0304.md), [N0305–N0324 source review](Provenance/N0305_N0324.md), [N0325–N0344 source review](Provenance/N0325_N0344.md), [N0345–N0364 source review](Provenance/N0345_N0364.md), [N0365–N0384 source review](Provenance/N0365_N0384.md), [N0385–N0400 source review](Provenance/N0385_N0400.md)
- [Contribution instructions](CONTRIBUTING.md), [release checklist](RELEASE_CHECKLIST.md)

## Reproduce

Pinned Lean 4.19.0 (6caaee842e94) and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

    lake exe cache get Mathlib
    lake build
    bash check.sh

The current verification records are independently checkable by source hash, recorded compiler output and a deterministic catalog/index checker. All 987 named theorem declarations, including 11 previously separately audited helper theorems, have explicit axiom reports. Standard permitted axioms are propext, Classical.choice and Quot.sound only, or none. No new theorem is counted from helper audits.

## Rights

[Apache-2.0](LICENSE) only to the extent contributors hold rights to independently created contributions. External source papers, exam scans, recordings and comparison datasets are not redistributed or relicensed. See [NOTICE](NOTICE).

