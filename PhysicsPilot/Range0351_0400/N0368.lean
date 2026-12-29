import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Signed passive photometry using the asinh magnitude transformation. -/
-- Primary source: https://arxiv.org/pdf/astro-ph/9903081#page=2
namespace PhysicsPilot.Range0351_0400.N0368
noncomputable section

def mag (a b x : ℝ) := -a*(Real.arsinh (x/(2*b))+Real.log b)
theorem decreasing (a b : ℝ) (ha : 0<a) (hb : 0<b) : StrictAnti (mag a b) := by
  intro x y hxy
  unfold mag
  have hh := Real.arsinh_strictMono (div_lt_div_of_pos_right hxy (show 0<2*b by positivity))
  nlinarith [mul_pos ha (sub_pos.mpr hh)]
theorem inverse (a b x : ℝ) (ha : 0<a) (hb : 0<b) :
    2*b*Real.sinh (-mag a b x/a-Real.log b)=x := by
  have h : -mag a b x/a-Real.log b=Real.arsinh (x/(2*b)) := by
    unfold mag
    field_simp [ne_of_gt ha]
  rw [h,Real.sinh_arsinh]
  field_simp [ne_of_gt hb]
theorem reflection (a b x : ℝ) : mag a b x+mag a b (-x)=2*mag a b 0 := by
  unfold mag
  rw [neg_div,Real.arsinh_neg,zero_div,Real.arsinh_zero]
  ring
theorem variance_comparison (a b x σ : ℝ) (ha : 0<a) (hb : 0<b) (hx : 0<x) (hs : 0<σ) :
    a^2*σ^2/(x^2+4*b^2)<a^2*σ^2/x^2 := by
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  nlinarith [sq_pos_of_pos hb]

end
#print axioms decreasing
#print axioms inverse
#print axioms reflection
#print axioms variance_comparison
end PhysicsPilot.Range0351_0400.N0368
