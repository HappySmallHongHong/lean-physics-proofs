import Mathlib.Tactic
/-! AAPT PhysicsBowl 2021 Q16 p.4. Three face orientations of a 10×6×2 cm cuboid.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=4
Uniform normal pressure model over the contacting full face and fixed positive force. -/
namespace PhysicsPilot.Range0101_0150.N0106
theorem face_extrema (a b c F : ℝ) (ha : 0<a) (hab : a≤b) (hbc : b≤c) (hF : 0<F) :
    F/(b*c) ≤ F/(a*c) ∧ F/(a*c) ≤ F/(a*b) ∧
    (F/(a*b))/(F/(b*c))=c/a := by
  have hb : 0<b := lt_of_lt_of_le ha hab
  have hc : 0<c := lt_of_lt_of_le hb hbc
  constructor
  · apply div_le_div_of_nonneg_left (le_of_lt hF) (by positivity)
    exact mul_le_mul_of_nonneg_right hab (le_of_lt hc)
  constructor
  · apply div_le_div_of_nonneg_left (le_of_lt hF) (by positivity)
    exact mul_le_mul_of_nonneg_left hbc (le_of_lt ha)
  · field_simp; ring
theorem exam (F : ℝ) (hF : 0<F) :
    F/60 ≤ F/20 ∧ F/20 ≤ F/12 ∧ (F/12)/(F/60)=5 := by
  have h := face_extrema 2 6 10 F (by norm_num) (by norm_num) (by norm_num) hF
  norm_num at h
  exact h
#print axioms face_extrema
#print axioms exam
end PhysicsPilot.Range0101_0150.N0106
