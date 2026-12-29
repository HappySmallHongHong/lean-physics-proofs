import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0131
-- AAPT 2019 Q31 p7, ideal isotropic source, distance ratio 15/2.
theorem intensity_ratio (i j : ℝ) (hi : 0 < i) (h : 2^2*j=15^2*i) : j/i=225/4 := by
  apply (div_eq_iff (ne_of_gt hi)).2
  linarith
theorem decibel_change : 17 < 10*Real.log (225/4)/Real.log 10 ∧
    10*Real.log (225/4)/Real.log 10 < 18 := by
  have hlog : 0 < Real.log (10:ℝ) := Real.log_pos (by norm_num)
  have lo := Real.log_lt_log (by positivity : (0:ℝ)<10^17)
    (show (10:ℝ)^17 < (225/4)^10 by norm_num)
  have hi := Real.log_lt_log (by positivity : (0:ℝ)<(225/4)^10)
    (show (225/4:ℝ)^10 < 10^18 by norm_num)
  rw [Real.log_pow, Real.log_pow] at lo hi
  norm_num at lo hi
  constructor
  · exact (lt_div_iff₀ hlog).2 (by linarith)
  · exact (div_lt_iff₀ hlog).2 (by linarith)
#print axioms intensity_ratio
#print axioms decibel_change
end PhysicsPilot.Range0101_0150.N0131
