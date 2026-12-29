import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Lu–Ren empirical normalized soil thermal conductivity Ke; mathematical positive saturation regime. -/
-- Primary source: https://www.mdpi.com/2076-3417/9/22/4799
namespace PhysicsPilot.Range0351_0400.N0359
noncomputable section

def ke (a s : ℝ) := Real.exp (a*(1-s^(a-1.33)))
theorem saturated (a : ℝ) : ke a 1=1 := by simp [ke]
theorem increasing (a x y : ℝ) (ha : 0<a) (ha1 : a<1.33) (hx : 0<x) (hxy : x<y) :
  ke a x<ke a y := by
  have h := Real.rpow_lt_rpow_of_neg hx hxy (show a-1.33 < 0 by linarith)
  unfold ke
  apply Real.exp_lt_exp.mpr
  nlinarith
theorem normalized_bounds (a s : ℝ) (ha : 0<a) (ha1 : a<1.33) (hs : 0<s) (hs1 : s≤1) :
  0<ke a s ∧ ke a s≤1 := by
  constructor
  · exact Real.exp_pos _
  · rcases eq_or_lt_of_le hs1 with rfl|h
    · rw [saturated]
    · rw [←saturated a]
      exact le_of_lt (increasing a s 1 ha ha1 hs h)

end
#print axioms saturated
#print axioms increasing
#print axioms normalized_bounds
end PhysicsPilot.Range0351_0400.N0359
