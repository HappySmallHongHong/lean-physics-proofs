import Mathlib

/- Source: https://doi.org/10.1121/1.399849
Uncorrected Bark relation; not the edge-corrected whole-scale empirical model. -/
namespace PhysicsPilot.Range0301_0350.N0335
noncomputable section

def bark (f : ℝ) := 26.81*f/(f+1960)-0.53
theorem strictly_increasing (x y : ℝ) (hx : 0≤x) (hxy : x<y) : bark x<bark y := by
  have hy : 0≤y := le_trans hx (le_of_lt hxy)
  unfold bark
  apply sub_lt_sub_right
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith
theorem upper (f : ℝ) (hf : 0≤f) : bark f<26.28 := by
  unfold bark
  have h : 26.81*f/(f+1960)<26.81 := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  linarith
theorem inverse (f : ℝ) (hf : 0≤f) : 1960*(bark f+0.53)/(26.28-bark f)=f := by
  have hd : (26.28-bark f) ≠ 0 := ne_of_gt (sub_pos.mpr (upper f hf))
  apply (div_eq_iff hd).2
  unfold bark
  field_simp [show f+1960 ≠ 0 by positivity]
  ring

end
#print axioms strictly_increasing
#print axioms upper
#print axioms inverse
end PhysicsPilot.Range0301_0350.N0335
