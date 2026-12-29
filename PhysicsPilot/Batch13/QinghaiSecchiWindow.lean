import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Remote Sensing 14 (2022) 3094 Eq2 empirical Secchi depth. K>0 m⁻¹, reflectance and contrast same units; positive logarithmic branch only. -/
namespace PhysicsBatch13.QinghaiSecchiWindow

noncomputable def depth (K R C : ℝ) := Real.log (|0.14-R|/C)/(2.5*K)
theorem mirrored_reflectance (K R C : ℝ) :
    depth K (0.28-R) C = depth K R C := by
  unfold depth
  rw [show (0.14:ℝ)-(0.28-R)=-(0.14-R) by ring,abs_neg]
theorem positive_depth (K R C : ℝ) (hK:0<K) (hC:0<C) (hR : C < |0.14-R|) :
    0<depth K R C := by
  unfold depth
  have hratio : 1 < |0.14-R| / C := (lt_div_iff₀ hC).mpr (by simpa using hR)
  exact div_pos (Real.log_pos hratio) (by positivity)
theorem inverse_K (K R C : ℝ) (hK:0<K) (hC:0<C) (hR : C < |0.14-R|) :
    Real.log (|0.14-R|/C)/(2.5*depth K R C)=K := by
  have hd := positive_depth K R C hK hC hR
  have hden : (2.5:ℝ)*depth K R C ≠ 0 := by positivity
  apply (div_eq_iff hden).mpr
  unfold depth
  field_simp [ne_of_gt hK]
  ring
#print axioms mirrored_reflectance
#print axioms positive_depth
#print axioms inverse_K

end PhysicsBatch13.QinghaiSecchiWindow
