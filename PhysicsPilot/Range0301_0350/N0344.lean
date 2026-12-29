import Mathlib

/- Source: https://docs.acescentral.com/encodings/acescct/
ACEScct official Eq1; exact decimal rounding at the branch join, not a claim of standard error. -/
namespace PhysicsPilot.Range0301_0350.N0344
noncomputable section

def linear (x : ℝ) := 10.5402377416545*x+0.0729055341958355
def logCurve (x : ℝ) := ((Real.log x/Real.log 2)+9.72)/17.52
theorem log_break : logCurve (1/128)=34/219 := by
  have h : (1:ℝ)/128=(2:ℝ)^(-7:ℤ) := by norm_num
  have h2 : Real.log (2:ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold logCurve
  rw [h,Real.log_zpow]
  field_simp [h2]
  ring
theorem printed_join_tolerance :
  |linear (1/128)-34/219| < 1/10^14 ∧
  |(0.155251141552511:ℝ)-34/219|<1/10^14 := by norm_num [linear,abs_lt]
theorem linear_inverse (x : ℝ) :
  (linear x-0.0729055341958355)/10.5402377416545=x := by
  unfold linear
  ring

end
#print axioms log_break
#print axioms printed_join_tolerance
#print axioms linear_inverse
end PhysicsPilot.Range0301_0350.N0344
