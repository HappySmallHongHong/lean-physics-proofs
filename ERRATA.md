# Independent source-local corrections / 独立勘误

These are limited observations about the publicly posted AAPT solutions PDF, not an allegation about the entire contest or an official correction. The physical pages and equations were inspected visually. We did not contact AAPT or the authors. Both multiple-choice answers are unchanged.

## Q28 — p.2: buoyancy in an accelerating elevator

[Question p.7](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=7), [official solutions p.2](https://aapt.org/Programs/PhysicsBowl/upload/PB25-Answers-solutions_v2.pdf#page=2).

The supplied explanation's assertion that the buoyant force stays unchanged is inconsistent with the stated new equilibrium. In the elevator frame, assuming incompressible water at rest relative to the elevator, the effective gravitational acceleration changes from g to 1.1g. Force balance for the floating block is ρ Vsub geff = m geff, so the submerged fraction is independent of geff. Meanwhile B1=mg and B2=1.1mg. Since m,g>0, B2>B1. The fraction remains 50%, but the force increases 10%. This does not describe the transient before the fluid reaches equilibrium.

[Formal verified correction](PhysicsPilot/PB2025Q28Erratum.lean) checks both conclusions and strict force growth.

## Q42 — p.3: cross-product sign

[Question p.10](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=10), [official solutions p.3](https://aapt.org/Programs/PhysicsBowl/upload/PB25-Answers-solutions_v2.pdf#page=3).

The answer −y is correct. The intermediate Cartesian cross product printed in the explanation has the wrong sign. In right-handed coordinates, y×x=−z, hence (−y)×x=+z, consistent with +z propagation. With B=(B,0,0), B>0, a transverse E=(0,E,0) has cross-product z component −EB; positive energy flow along +z therefore implies E<0. The correction relies on the stated right-handed convention and plane-wave model.

[Formal verification](PhysicsPilot/PB2025Q42Erratum.lean) proves the sign and direction implication. General cross-product laws and electromagnetic plane-wave results already exist in Mathlib/Physlib; this is specifically an editorial correction, not a novelty claim.

## Batch02 — local corrections

# AAPT 2025 PhysicsBowl Q49 — official explanation contradicts correct answer

Source: [official exam p.12](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=12) and [official solutions p.4](https://aapt.org/Programs/PhysicsBowl/upload/PB25-Answers-solutions_v2.pdf#page=4), version v2. Checked primary PDF and visually verified explanation paragraph. Answer E is correct: net electric field along negative x and total potential zero. Solution text nevertheless claims the fields have opposite directions and cancel, yielding zero net field.

In the source +q at x=d, −q at x=−d, q,d>0. At x=0 both fields point along negative x (away from positive charge and toward negative charge). Signed sum −2kq/d² is strictly negative; scalar potentials kq/d and −kq/d cancel. Lean companion defines signed on-axis point-charge field kQ(x−a)/|x−a|³ and potential kQ/|x−a| and proves both signed contributions, net field and potential. SI units and positivity explicit in source.

Correction of local published explanation, not answer key letter E, not new counted exercise, not new physical law. No official acknowledgement or corrigendum claimed. Visual evidence independently confirmed rather than relying on OCR. No source page images redistributed.


### Anjos–Oliveira–Azevedo, author preprint arXiv:2409.00229v1, p.4

The preprint wording says the positive reciprocal-resistance Fibonacci sequence tends to zero, although its next line and reciprocal relationship imply the opposite. Under positive initial values, the [checked module](PhysicsPilot/Batch02/AnjosFibonacciNetworkDuality.lean) proves growth at least linear and divergence to positive infinity, consistent with the stated positive recurrence. This addresses the arXiv v1 text as inspected, not the final journal edition and not a claim about full infinite networks. This note links an already counted main module and is not counted twice.


## Batch03 — two locally checked correction companions

# Two scoped AAPT 2026 corrections (not counted as new main modules)

- Q31, [official solution p2](https://aapt.org/Programs/PhysicsBowl/upload/2026-Answers-solutions.pdf#page=2): correctly identifies the submerged fraction halves. In the newly equilibrated floating block, actual buoyant force is unchanged, equal to mg; the printed explanation says it doubles, which would hold only if submerged volume were held fixed. PB2026Q31Erratum verifies equilibrium, half volume and ratio. No assertion that official answer B is wrong.
- Q49, [official solution p3](https://aapt.org/Programs/PhysicsBowl/upload/2026-Answers-solutions.pdf#page=3): the official solutions explicitly acknowledge the sign switch in option C. PB2026Q49Erratum independently verifies P1−P2=ρv1²((A1/A2)²−1)/2 positive for narrowing with positive flux. This is not a newly discovered source error. These are conditioned mathematical deductions, not experimental validation.

[Q31 Lean](PhysicsPilot/Batch03/PB2026Q31Erratum.lean) · [Q49 Lean](PhysicsPilot/Batch03/PB2026Q49Erratum.lean).

## Batch 04 independently checked corrections

- [PB2024Q37Erratum](PhysicsPilot/Batch04/PB2024Q37Erratum.lean) — v²=TLs²/m, v=s√(TL/m), v<√(TLs/m) for 0<s<1; [primary source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=8) and [precise source account](Batch04/PRIOR_ART.md).
- [MathurThermalSlopeErratum](PhysicsPilot/Batch04/MathurThermalSlopeErratum.lean) — After correct Eq.(9) the published prose calls slope τ; actual slope is −1/τ, never equals positive τ; proof and τ=2 counterexample. Not counted.; [primary source](https://strathprints.strath.ac.uk/55367/1/Mathur_Glesk_Buis_IETHTL2016_thermal_time_constant_optimizing_the_skin_temperature_predictive_modelling.pdf#page=3) and [precise source account](Batch04/PRIOR_ART.md).

## Batch 05 independently checked corrections

- [PB2023Q33Erratum](PhysicsPilot/Batch05/PB2023Q33Erratum.lean) — Printed baseline digits 104 kW differ from official solution interpretation 10⁴ kW. Derived percentages 0.02184% and 2.1% in the same ideal model; see [local source account](Batch05/PRIOR_ART.md).
- [GABPolynomialErratum](PhysicsPilot/Batch05/GABPolynomialErratum.lean) — Foods 13:197 p.9 Eq. (17) and subsequent recovery equations do not follow from Eq. (16). Exact correction and two counterexamples; see [local source account](Batch05/PRIOR_ART.md). No claim about empirical fit or author intent.

## Batch 06 independent scope/sign corrections (not counted)

- [PB2022Q29Erratum](PhysicsPilot/Batch06/PB2022Q29Erratum.lean) — The given bicycle translational speed and total power identify equivalent translational force, not unique mean force along the pedal motion. Two distinct pedal-force/velocity pairs provide an exact counterexample under the constant mean tangential model. Source-local scope clarification, not confirmed official erratum.
- [PB2022Q50Erratum](PhysicsPilot/Batch06/PB2022Q50Erratum.lean) — Isobaric compression at positive pressure: −101300 J work by gas, +101300 J work on gas, whereas source choices all negative. Official choice C gives the former. See [exact source details and scope](Batch06/PRIOR_ART.md). No claim about empirical data or formal official acknowledgement.

## Batch07 — 2021 local source arithmetic and explanation corrections

- [Q30 exam p.8](https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=8), [official p.2](https://www.aapt.org/Programs/PhysicsBowl/upload/2021-Answers-with-solutions-2.pdf#page=2). The displayed equation uses t for fall duration in 5t²=340(2.5−t), then identifies t with 0.085 s. That numerical value cannot satisfy the equation; acoustic delay lies between 0.084 and 0.086 s under the same assumed speed. Answer C remains correct. [Independent companion](PhysicsPilot/Batch07/PB2021Q30Erratum.lean).
- [Q46 exam p.11](https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=11), [official p.3](https://www.aapt.org/Programs/PhysicsBowl/upload/2021-Answers-with-solutions-2.pdf#page=3). At rounded Kelvin values 1000 and 800, the ratio is 0.8 and Carnot efficiency is 0.2; printed 0.8×2000 equals 1600, not 400. Exact Kelvin offset yields slightly below 400 J. Answer A remains correct. [Independent companion](PhysicsPilot/Batch07/PB2021Q46Erratum.lean).
- Q33 linked explanation clarification (not counted as a separate file): identical uniform rods alone do not imply equal periods about different pivots. The diagram gives 12 equal divisions, pivots offset L/3 and L/4 from the centroid; the product L²/12 yields equal small-angle physical-pendulum periods via the parallel-axis relation. [Formal deduction](PhysicsPilot/Batch07/PB2021Q33.lean). Answer A remains correct.

These are independently proven source-local observations, not organizer-issued corrigenda or claims of novel physical laws.

## Batch08 — linked 2019 source observation (not separately counted)

- AAPT 2019 Q24 [exam p6](https://www.aapt.org/Programs/PhysicsBowl/upload/2019-PhysicsBowl-Exam.pdf#page=6) and [official p2](https://www.aapt.org/Programs/PhysicsBowl/upload/2019-PhysicsBowl-Answers-with-solutions_Revised-2.pdf#page=2): bottom-right 36mA is associated with the 200Ω resistor, not the 400Ω upper resistor mistakenly repeated in the explanation. The diagram, KCL and Ohm-law derivation yield correct answer B. [Lean model](PhysicsPilot/Batch08/PB2019Q24Q25.lean). Not an organizer-issued correction.

## Batch 12 — separate signed-component ambiguity (not counted)

- [PB2015Q43Erratum](PhysicsPilot/Batch12/PB2015Q43Erratum.lean): [original exam p10](https://aapt.org/Programs/PhysicsBowl/upload/2015-PhysicsBowl-Final.pdf#page=10), [official p6](https://www.aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2015_Solutions.pdf#page=6). The data determine y-momentum square224, so both ±√224 satisfy the stated model; B≈15 is the positive magnitude. No y-direction premise, hence signed ambiguity only; not a claim that multiple-choice magnitude or official key is false. See [scope](Batch12/SOURCES.md).
