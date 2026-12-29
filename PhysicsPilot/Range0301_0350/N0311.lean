import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2010.pdf#page=11
2010 AAPT PhysicsBowl Q50. Ideal equal-rest-mass passive relativistic inelastic toy objects. Normalize c=1 and take gamma=5/3 from beta=4/5; final rest mass need not equal 2m. -/
namespace PhysicsPilot.Range0301_0350.N0311
theorem initial_gamma (γ : ℝ) (hγ:0<γ) (h:γ^2*(1-(4/5:ℝ)^2)=1) : γ=5/3 := by
  nlinarith [sq_nonneg (γ-5/3), mul_nonneg hγ.le (by linarith : 0≤γ+5/3)]
theorem final_beta (m γ E p β : ℝ) (hm:0<m) (hγ:γ=5/3)
    (he:E=m*(γ+1)) (hp:p=m*γ*(4/5)) (hf:p=E*β) : β=1/2 := by
  rw [hγ] at he hp
  rw [he,hp] at hf
  have h:(β-1/2)*m=0:=by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hm.ne')
#print axioms initial_gamma
#print axioms final_beta
end PhysicsPilot.Range0301_0350.N0311
