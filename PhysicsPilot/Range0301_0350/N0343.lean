import Mathlib

/- Source: https://www.itu.int/dms_pubrec/itu-r/rec/bt/R-REC-BT.1886-0-201103-I%21%21PDF-E.pdf#page=4
Reference display EOTF, normalized black and white luminance roots x and y. Positive gamma. -/
namespace PhysicsPilot.Range0301_0350.N0343
noncomputable section

def luminance (x y g v : ℝ) := (x+(y-x)*v)^g
theorem endpoints (x y g : ℝ) : luminance x y g 0=x^g ∧ luminance x y g 1=y^g := by
  unfold luminance
  constructor <;> congr 1 <;> ring
theorem strictly_increasing (x y g v w : ℝ) (hx : 0≤x) (hxy : x<y) (hg : 0<g) (hv : 0≤v) (hvw : v<w) :
  luminance x y g v<luminance x y g w := by
  unfold luminance
  have hh : 0<y-x := sub_pos.mpr hxy
  exact Real.rpow_lt_rpow (by positivity) (by nlinarith [mul_pos hh (sub_pos.mpr hvw)]) hg
theorem gain_lift (x y g v : ℝ) (hx : 0≤x) (hxy : x<y) (hv : 0≤v) :
  luminance x y g v=(y-x)^g*(max (v+x/(y-x)) 0)^g := by
  have hd : 0<y-x := sub_pos.mpr hxy
  rw [max_eq_left (by positivity : 0≤v+x/(y-x)),← Real.mul_rpow (le_of_lt hd) (by positivity)]
  unfold luminance
  congr 1
  field_simp [ne_of_gt hd]
  ring

end
#print axioms endpoints
#print axioms strictly_increasing
#print axioms gain_lift
end PhysicsPilot.Range0301_0350.N0343
