import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://doi.org/10.1016/0304-3800(88)90057-9
namespace PhysicsPilot.Range0351_0400.N0389
noncomputable section

def F (x w : ℝ) := (2+w)*x/(x^2+w*x+1)
theorem positive (x w : ℝ) (hx : 0<x) (hw : 0≤w) : 0<F x w := by
  unfold F
  positivity
theorem peak (x w : ℝ) (hx : 0<x) (hw : 0≤w) :
    F x w≤1 ∧ (F x w=1 ↔ x=1) := by
  have hd : 0<x^2+w*x+1 := by positivity
  unfold F
  constructor
  · apply (div_le_iff₀ hd).mpr
    nlinarith [sq_nonneg (x-1)]
  rw [div_eq_iff (ne_of_gt hd)]
  constructor
  · intro h
    have hsq : (x-1)^2=0 := by nlinarith
    nlinarith
  · intro h
    subst x
    ring
theorem reciprocal (x w : ℝ) (hx : 0<x) (hw : 0≤w) : F x w=F (x⁻¹) w := by
  have hd : 0<x^2+w*x+1 := by positivity
  have hi : 0<x⁻¹ := inv_pos.mpr hx
  have hdi : 0<(x⁻¹)^2+w*x⁻¹+1 := by positivity
  unfold F
  field_simp [ne_of_gt hx,ne_of_gt hd,ne_of_gt hdi]
  ring

end
#print axioms positive
#print axioms peak
#print axioms reciprocal
end PhysicsPilot.Range0351_0400.N0389
