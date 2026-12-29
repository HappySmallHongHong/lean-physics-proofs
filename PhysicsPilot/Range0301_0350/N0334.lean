import Mathlib

/- Source: https://www.datacolor.com/wp-content/uploads/2022/03/color_differencestolerances.pdf#page=3
CIE94 reference-oriented chroma contribution under unit parametric factors and same lightness/hue. -/
namespace PhysicsPilot.Range0301_0350.N0334
noncomputable section

def chromaTerm (ref test : ℝ) := ((ref-test)/(1+0.045*ref))^2
theorem asymmetric_example : chromaTerm 1 2 ≠ chromaTerm 2 1 := by norm_num [chromaTerm]
theorem forward_larger (x y : ℝ) (hx : 0≤x) (hxy : x<y) : chromaTerm y x<chromaTerm x y := by
  have hy : 0≤y := le_trans hx (le_of_lt hxy)
  have hn : 0<y-x := sub_pos.mpr hxy
  have ha : 0<1+0.045*x := by positivity
  have hb : 0<1+0.045*y := by positivity
  have hc : (y-x)/(1+0.045*y)<(y-x)/(1+0.045*x) := by
    apply (div_lt_div_iff₀ hb ha).2
    nlinarith
  have hd : 0≤(y-x)/(1+0.045*y) := by positivity
  have he : 0≤(y-x)/(1+0.045*x) := by positivity
  have heq : (x-y)/(1+0.045*x) = -((y-x)/(1+0.045*x)) := by rw [← neg_div]; congr 1; ring
  unfold chromaTerm
  rw [heq]
  nlinarith

end
#print axioms asymmetric_example
#print axioms forward_larger
end PhysicsPilot.Range0301_0350.N0334
