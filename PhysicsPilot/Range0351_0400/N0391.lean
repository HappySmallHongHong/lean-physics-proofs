import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://directives.nrcs.usda.gov/sites/default/files2/1712930608/7300.pdf#page=9
namespace PhysicsPilot.Range0351_0400.N0391
noncomputable section

def Q (x s : ℝ) := x^2/(x+s)
theorem range (x s : ℝ) (hx : 0<x) (hs : 0<s) : 0<Q x s ∧ Q x s<x := by
  unfold Q
  refine ⟨by positivity,?_⟩
  apply (div_lt_iff₀ (by positivity : 0<x+s)).mpr
  nlinarith [mul_pos hx hs]
theorem increasing_x (x y s : ℝ) (hx : 0<x) (hxy : x<y) (hs : 0<s) : Q x s<Q y s := by
  have hy : 0<y := hx.trans hxy
  unfold Q
  apply (div_lt_div_iff₀ (by positivity : 0<x+s) (by positivity : 0<y+s)).mpr
  have hp := mul_pos (sub_pos.mpr hxy) (show 0<x*y+s*(x+y) by positivity)
  nlinarith
theorem decreasing_s (x s t : ℝ) (hx : 0<x) (hs : 0<s) (hst : s<t) : Q x t<Q x s := by
  unfold Q
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
theorem retained (x s : ℝ) (hx : 0<x) (hs : 0<s) : x-Q x s=x*s/(x+s) := by
  unfold Q
  field_simp [ne_of_gt (show 0<x+s by positivity)]
  ring
theorem inverse_s (x s : ℝ) (hx : 0<x) (hs : 0<s) : s=x^2/Q x s-x := by
  have hq : 0<Q x s := (range x s hx hs).1
  have he : (x+s)*Q x s=x^2 := by
    unfold Q
    field_simp [ne_of_gt (show 0<x+s by positivity)]
  have hh : x^2/Q x s=x+s := (div_eq_iff (ne_of_gt hq)).2 he.symm
  rw [hh]
  ring

end
#print axioms range
#print axioms increasing_x
#print axioms decreasing_s
#print axioms retained
#print axioms inverse_s
end PhysicsPilot.Range0351_0400.N0391
