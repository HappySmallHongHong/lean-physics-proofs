import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://agupubs.onlinelibrary.wiley.com/doi/10.1002/rog.20009
namespace PhysicsPilot.Range0351_0400.N0398
noncomputable section

def E (e T : ℝ) := 0.7+0.0000595*e*Real.exp (1500/T)
theorem increasing_e (e f T : ℝ) (h : e<f) : E e T<E f T := by
  unfold E
  have hp := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h (show (0:ℝ)<0.0000595 by norm_num)) (Real.exp_pos (1500/T))
  linarith
theorem decreasing_T (e T U : ℝ) (he : 0<e) (hT : 0<T) (h : T<U) : E e U<E e T := by
  unfold E
  have hh := div_lt_div_of_pos_left (show (0:ℝ)<1500 by norm_num) hT h
  exact add_lt_add_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hh) (by positivity)) _
theorem inverse_e (e T : ℝ) : (E e T-0.7)/(0.0000595*Real.exp (1500/T))=e := by
  unfold E
  have h : Real.exp (1500/T) ≠ 0 := ne_of_gt (Real.exp_pos _)
  field_simp [h]
  ring
theorem at_most_one (e T : ℝ) :
    E e T≤1 ↔ e≤0.3/(0.0000595*Real.exp (1500/T)) := by
  unfold E
  rw [le_div_iff₀ (by positivity : 0<0.0000595*Real.exp (1500/T))]
  constructor <;> intro h <;> nlinarith

end
#print axioms increasing_e
#print axioms decreasing_T
#print axioms inverse_e
#print axioms at_most_one
end PhysicsPilot.Range0351_0400.N0398
