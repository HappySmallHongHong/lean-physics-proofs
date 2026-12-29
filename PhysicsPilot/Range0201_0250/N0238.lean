import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- AAPT 2014 Q48, school single-slit first minimum. Half-width .5 m, screen 1.25 m, wavelength .6328µm. Positive sine and aperture; no device design. -/
namespace PhysicsPilot.Range0201_0250.N0238

theorem exact_aperture (s a : ℝ) (_hs : 0 < s) (ha : 0 < a)
    (geom : 29*s^2 = 4) (dif : a*s = 0.6328) :
    a^2 = (0.3164)^2*29 ∧ 1.70 < a ∧ a < 1.71 := by
  have hds : a^2*s^2 = (0.6328:ℝ)^2 := by nlinarith [congrArg (fun x : ℝ => x^2) dif]
  have hmul := congrArg (fun x : ℝ => a^2*x) geom
  have hsq : a^2 = (0.3164)^2*29 := by nlinarith
  refine ⟨hsq,?_,?_⟩
  · by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1.70+a by positivity)]
  · by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1.71+a by positivity)]
#print axioms exact_aperture

end PhysicsPilot.Range0201_0250.N0238
