import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://www.sony.jp/ls-camera/knowledge/pdf/TechnicalSummary_for_S-Gamut3Cine_S-Gamut3_S-Log3_V1_00.pdf#page=7
namespace PhysicsPilot.Range0351_0400.N0385
noncomputable section

-- Passive digital transfer encoding; branch-specific exact real formula.
def lin (r : ℝ) := (r * (171.2102946929-95)/0.01125+95)/1023
def lg (r : ℝ) := (420+261.5 * (Real.log ((r+0.01)/0.19)/Real.log 10))/1023
def invLin (y : ℝ) := (1023*y-95)*0.01125/(171.2102946929-95)
def invLog (y : ℝ) := 0.19 * Real.exp ((1023*y-420)*Real.log 10/261.5)-0.01
theorem references : lin 0=95/1023 ∧ lg 0.18=420/1023 := by
  constructor
  · norm_num [lin]
  · unfold lg
    rw [show ((0.18:ℝ)+0.01)/0.19=1 by norm_num, Real.log_one]
    norm_num
theorem linear_inverse (r : ℝ) : invLin (lin r)=r := by
  unfold invLin lin
  ring
theorem linear_increasing (r s : ℝ) (h : r<s) : lin r<lin s := by
  unfold lin
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply add_lt_add_right
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact mul_lt_mul_of_pos_right h (by norm_num)
theorem log_inverse (r : ℝ) (h : 0<r+0.01) : invLog (lg r)=r := by
  have hh : Real.log (10:ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold invLog lg
  have he : (1023 * ((420+261.5*(Real.log ((r+0.01)/0.19)/Real.log 10))/1023)-420)*Real.log 10/261.5 = Real.log ((r+0.01)/0.19) := by field_simp [hh]; ring
  rw [he, Real.exp_log (by positivity)]
  ring
theorem log_increasing (r s : ℝ) (hr : 0<r+0.01) (h : r<s) : lg r<lg s := by
  have h1 : 0<(r+0.01)/0.19 := by positivity
  have h2 : (r+0.01)/0.19<(s+0.01)/0.19 := div_lt_div_of_pos_right (add_lt_add_right h _) (by norm_num)
  have h3 := Real.strictMonoOn_log h1 (h1.trans h2) h2
  have h4 := div_lt_div_of_pos_right h3 (Real.log_pos (show (1:ℝ)<10 by norm_num))
  unfold lg
  exact div_lt_div_of_pos_right (add_lt_add_left (mul_lt_mul_of_pos_left h4 (by norm_num)) _) (by norm_num)

end
#print axioms references
#print axioms linear_inverse
#print axioms linear_increasing
#print axioms log_inverse
#print axioms log_increasing
end PhysicsPilot.Range0351_0400.N0385
