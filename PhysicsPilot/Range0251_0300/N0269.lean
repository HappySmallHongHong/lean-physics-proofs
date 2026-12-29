import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/2072-4292/15/22/5431
Remote Sensing 15(22)5431 Eq2 passive aerosol spectral power law. Positive wavelengths, positive optical-depth scale, fixed exponent; source https://www.mdpi.com/2072-4292/14/3/761 Eq2 same; its Eq3 sign is inconsistent with Eq2, so the inversion here follows Eq2. Conditional model, no instrument design. -/
namespace PhysicsPilot.Range0251_0300.N0269
noncomputable def depth (b a l : ℝ) := b*l^(-a)
theorem exponent_inverse (b a l m : ℝ) (hb:0<b) (hl:0<l) (hm:0<m) (hne:l≠m) :
    a= -(Real.log (depth b a l/depth b a m))/Real.log (l/m) := by
  have hln : Real.log (l/m)≠0 := by
    intro h
    have ee := Real.exp_log (div_pos hl hm)
    rw [h,Real.exp_zero] at ee
    exact hne ((div_eq_one_iff_eq hm.ne').mp ee.symm)
  have h1 : 0<depth b a l := by unfold depth; positivity
  have h2 : 0<depth b a m := by unfold depth; positivity
  rw [Real.log_div h1.ne' h2.ne',depth,depth,Real.log_mul hb.ne' (Real.rpow_pos_of_pos hl _).ne',
      Real.log_mul hb.ne' (Real.rpow_pos_of_pos hm _).ne',Real.log_rpow hl,Real.log_rpow hm,
      Real.log_div hl.ne' hm.ne'] at *
  field_simp [hln]
  ring
theorem band_transitivity (b a x y z : ℝ) (hb:0<b) (hy:0<y) (hz:0<z) :
    depth b a x/depth b a z=(depth b a x/depth b a y)*(depth b a y/depth b a z) := by
  have h1 : depth b a y≠0 := by unfold depth; positivity
  have h2 : depth b a z≠0 := by unfold depth; positivity
  field_simp [h1,h2]
#print axioms exponent_inverse
#print axioms band_transitivity
end PhysicsPilot.Range0251_0300.N0269
