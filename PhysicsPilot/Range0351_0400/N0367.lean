import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Ideal two equal heat increments: partial melting followed by completion and liquid warming. -/
-- Primary source: https://aapt.org/programs/physicsbowl/upload/PhysicsBowl_2007.pdf#page=10
namespace PhysicsPilot.Range0351_0400.N0367
noncomputable section

theorem melted_fraction (a L c d : ℝ) (hL : 0<L) (hc : 0<c) (hd : 0<d)
    (h : a*L=(1-a)*L+c*d) : 1/2<a := by
  by_contra! ha
  have hh := mul_nonneg (sub_nonneg.mpr (show 2*a≤1 by linarith)) (le_of_lt hL)
  nlinarith [mul_pos hc hd]
theorem unique_ratio (a L c d : ℝ) (hL : 0<L) (hc : 0<c) (hd : 0<d)
    (h : a*L=(1-a)*L+c*d) : L/c=d/(2*a-1) := by
  have ha := melted_fraction a L c d hL hc hd h
  apply (div_eq_div_iff (ne_of_gt hc) (by linarith : 2*a-1≠0)).mpr
  nlinarith
theorem source_ratio (L c : ℝ) (hL : 0<L) (hc : 0<c)
    (h : (3/4:ℝ)*L=(1-3/4)*L+c*40) : L/c=80 := by
  have he:=unique_ratio (3/4) L c 40 hL hc (by norm_num) h
  norm_num at he
  exact he

end
#print axioms melted_fraction
#print axioms unique_ratio
#print axioms source_ratio
end PhysicsPilot.Range0351_0400.N0367
