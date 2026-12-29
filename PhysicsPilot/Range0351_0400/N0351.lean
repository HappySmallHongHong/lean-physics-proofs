import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Abstract normalized kinetic energy comparison at beta 0.3 and 0.6, no physical beam apparatus. -/
-- Primary source: https://aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2008_Exam.pdf#page=9
namespace PhysicsPilot.Range0351_0400.N0351
noncomputable section

def gamma (b : ℝ) := 1/Real.sqrt (1-b^2)
theorem gamma_values : gamma (3/10)=10/Real.sqrt 91 ∧ gamma (3/5)=5/4 := by
  unfold gamma
  rw [show (1:ℝ)-(3/10)^2=91*(1/10)^2 by norm_num,
    Real.sqrt_mul (by norm_num : (0:ℝ)≤91),Real.sqrt_sq (by norm_num : (0:ℝ)≤1/10)]
  rw [show (1:ℝ)-(3/5)^2=(4/5)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4/5)]
  constructor
  · ring
  · norm_num
theorem ratio_exact : (gamma (3/5)-1)/(gamma (3/10)-1)=(91+10*Real.sqrt 91)/36 := by
  rw [gamma_values.1,gamma_values.2]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤91)
  have hp := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<91)
  have hn : 10-Real.sqrt 91≠0 := by intro h; nlinarith
  have hd : 10/Real.sqrt 91-1≠0 := by
    intro h
    have he : 10/Real.sqrt 91=1 := by linarith
    have := (div_eq_iff (ne_of_gt hp)).1 he
    nlinarith
  field_simp [ne_of_gt hp,hn,hd]
  nlinarith
theorem ratio_interval : 5.17<(gamma (3/5)-1)/(gamma (3/10)-1) ∧ (gamma (3/5)-1)/(gamma (3/10)-1)<5.19 := by
  rw [ratio_exact]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤91)
  have h0 := Real.sqrt_nonneg 91
  have hl : 9.53<Real.sqrt 91 := by
    by_contra! h; nlinarith [mul_self_le_mul_self h0 h]
  have hh : Real.sqrt 91<9.55 := by
    by_contra! h; nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤9.55) h]
  constructor <;> linarith

end
#print axioms gamma_values
#print axioms ratio_exact
#print axioms ratio_interval
end PhysicsPilot.Range0351_0400.N0351
