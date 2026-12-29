import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://academic.oup.com/mnras/article/458/2/1427/2589008
Olivero–Longbothum approximate Voigt FWHM with rounded constants 0.5346 and 0.2166; mathematical behavior of approximation, not exact line-profile convolution or apparatus calibration. -/
namespace PhysicsPilot.Range0301_0350.N0318
noncomputable def width (l g : ℝ) := 0.5346*l+Real.sqrt (0.2166*l^2+g^2)
theorem gaussian_endpoint (g : ℝ) (hg:0≤g) : width 0 g=g := by
  simp [width,Real.sqrt_sq hg]
theorem greater_gaussian (l g : ℝ) (hl:0<l) (hg:0≤g) : g<width l g := by
  have hsq:g^2≤0.2166*l^2+g^2:=by nlinarith
  have h:=Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hg] at h
  unfold width
  linarith
theorem strictly_increases_l (x y g : ℝ) (hx:0≤x) (hxy:x<y) : width x g<width y g := by
  unfold width
  have hxy2:x^2≤y^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (by linarith : 0≤y+x)]
  have h:=Real.sqrt_le_sqrt (by nlinarith : (0.2166:ℝ)*x^2+g^2≤0.2166*y^2+g^2)
  linarith
#print axioms gaussian_endpoint
#print axioms greater_gaussian
#print axioms strictly_increases_l
end PhysicsPilot.Range0301_0350.N0318
