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
