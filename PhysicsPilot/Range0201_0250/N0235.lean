import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- AAPT 2014 Q20, static equilibrium perpendicular normal 62 N, friction 38 N, g=10 m/s²; friction need not reach limit. -/
namespace PhysicsPilot.Range0201_0250.N0235

theorem mass_and_slack (m : ℝ) (hm : 0 < m)
    (h : (10*m)^2 = 62^2+38^2) :
    m^2 = 52.88 ∧ 7.27 < m ∧ m < 7.28 ∧
      (38:ℝ) < 0.92*62 := by
  have hs : m^2 = 52.88 := by nlinarith
  refine ⟨hs, ?_, ?_, by norm_num⟩
  · by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 7.27+m by positivity)]
  · by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 7.28+m by positivity)]
#print axioms mass_and_slack

end PhysicsPilot.Range0201_0250.N0235
