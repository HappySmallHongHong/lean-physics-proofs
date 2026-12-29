import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0125
-- AAPT PhysicsBowl 2019 Q8 p3: ideal thin lens, source/receiver separation 72 cm.
-- The positive distances satisfy the reciprocal lens law; uniqueness is assumed.
theorem unique_position (f x : ℝ) (hx : 0 < x) (hy : x < 72)
    (he : x * (72 - x) = 72*f)
    (hu : ∀ y : ℝ, 0 < y → y < 72 → y*(72-y)=72*f → y=x) :
    x=36 ∧ f=18 := by
  have h := hu (72-x) (by linarith) (by linarith) (by nlinarith)
  constructor <;> nlinarith
theorem witness : ∀ x : ℝ, x*(72-x)=72*18 ↔ x=36 := by
  intro x
  constructor
  · intro h
    nlinarith [sq_nonneg (x-36)]
  · rintro rfl
    norm_num
#print axioms unique_position
#print axioms witness
end PhysicsPilot.Range0101_0150.N0125
