import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- AAPT 2014 Q18, wood rectangular block 17.8 g, sides 3,4,2 cm. Exact density in kg/m³ plus nearest-integer rounding interval. -/
namespace PhysicsPilot.Range0201_0250.N0234

theorem density_conversion (rho : ℝ)
    (h : rho * ((3/100)*(4/100)*(2/100)) = 17.8/1000) :
    rho = 2225/3 ∧ 741.5 < rho ∧ rho < 742.5 := by
  constructor
  · norm_num at h ⊢
    linarith
  constructor <;> norm_num at h ⊢ <;> linarith
-- Additional independent rounding-box model, cm/g: source did not assert these error bounds.
theorem rounding_box (m l w h : ℝ)
    (hm : 17.75≤m ∧ m≤17.85) (hl : 2.995≤l ∧ l≤3.005)
    (hw : 3.995≤w ∧ w≤4.005) (hh : 1.995≤h ∧ h≤2.005) :
    735 < 1000*m/(l*w*h) ∧ 1000*m/(l*w*h)<748 := by
  have hL : 0<l := by linarith [hl.1]
  have hW : 0<w := by linarith [hw.1]
  have hH : 0<h := by linarith [hh.1]
  have hp : 0<l*w*h := by positivity
  have hlo : (2.995:ℝ)*3.995≤l*w :=
    mul_le_mul hl.1 hw.1 (by norm_num) hL.le
  have hhi : l*w≤(3.005:ℝ)*4.005 :=
    mul_le_mul hl.2 hw.2 hW.le (by norm_num)
  have hlo' : (2.995:ℝ)*3.995*1.995≤l*w*h :=
    mul_le_mul hlo hh.1 (by norm_num) (by positivity)
  have hhi' : l*w*h≤(3.005:ℝ)*4.005*2.005 :=
    mul_le_mul hhi hh.2 hH.le (by norm_num)
  constructor
  · apply (lt_div_iff₀ hp).mpr
    nlinarith [hm.1]
  · apply (div_lt_iff₀ hp).mpr
    nlinarith [hm.2]
#print axioms rounding_box
#print axioms density_conversion

end PhysicsPilot.Range0201_0250.N0234
