import Mathlib.Tactic

/-! AAPT PhysicsBowl 2025 Q42 official solution p.3: local cross-product sign typo.
A right-handed Cartesian coordinate convention defines the z component as E_x B_y−E_y B_x.
At the cited point E is parallel to −y, B parallel to +x. Their cross product is +z, not −z.
The answer −y is still correct assuming positive Poynting proportionality and transverse E.
https://aapt.org/Programs/PhysicsBowl/upload/PB25-Answers-solutions_v2.pdf#page=3 -/
namespace PhysicsPilot.Corrections.C0002

def cross (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)

theorem sign : cross (0,-1,0) (1,0,0) = (0,0,1) ∧
    cross (0,-1,0) (1,0,0) ≠ (0,0,-1) := by
  constructor <;> norm_num [cross]

theorem fieldDirection (E B : ℝ) (hB : 0 < B)
    (hS : 0 < (cross (0,E,0) (B,0,0)).2.2) : E < 0 := by
  simp [cross] at hS
  by_contra! he
  nlinarith [mul_nonneg he hB.le]

#print axioms sign
#print axioms fieldDirection
end PhysicsPilot.Corrections.C0002
