import Mathlib

/- Source: https://srd.nist.gov/jpcrdreprint/1.555997.pdf#page=10
Kirkwood–Fröhlich normalized left-hand side of Eq19, fixed positive induced-polarization permittivity. -/
namespace PhysicsPilot.Range0301_0350.N0340
noncomputable section

def factor (a e : ℝ) := (e-a)*(2*e+a)/(e*(a+2)^2)

theorem rearrangement (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    factor a e = (2*e-a-a^2/e)/(a+2)^2 := by
  unfold factor
  field_simp [ne_of_gt he,show a+2 ≠ 0 by positivity]
  ring

theorem strictly_increasing (a x y : ℝ) (ha : 0 < a) (hx : 0 < x) (hxy : x < y) :
    factor a x < factor a y := by
  have hy := lt_trans hx hxy
  rw [rearrangement a x ha hx,rearrangement a y ha hy]
  apply (div_lt_div_iff_of_pos_right (by positivity : 0<(a+2)^2)).2
  have hh : a^2/y < a^2/x := by
    exact div_lt_div_of_pos_left (by positivity) hx hxy
  linarith

theorem zero (a : ℝ) : factor a a = 0 := by simp [factor]

theorem positive_iff (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    0<factor a e ↔ a<e := by
  constructor
  · intro h
    by_contra! h'
    rcases eq_or_lt_of_le h' with hEq|hlt
    · rw [hEq,zero] at h
      exact (lt_irrefl 0 h)
    · have hh := strictly_increasing a e a ha he hlt
      rw [zero] at hh
      linarith
  · intro h
    simpa [zero] using strictly_increasing a a e ha ha h

end
#print axioms rearrangement
#print axioms strictly_increasing
#print axioms zero
#print axioms positive_iff
end PhysicsPilot.Range0301_0350.N0340
