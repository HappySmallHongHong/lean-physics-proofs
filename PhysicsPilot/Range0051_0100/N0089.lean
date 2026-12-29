import Mathlib.Tactic
/-! AAPT PhysicsBowl 2022 Q30, p.7. Five equal-duration ticker intervals. 60 Hz. Average speed = total path distance / total duration.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=7 -/
namespace PhysicsPilot.Range0051_0100.N0089
theorem average (f d₁ d₂ d₃ d₄ d₅ v:ℝ) (hf:0<f)
    (timing:v*(5/f)=d₁+d₂+d₃+d₄+d₅) :
    v=f*(d₁+d₂+d₃+d₄+d₅)/5 := by
  apply (eq_div_iff (by norm_num)).2
  field_simp [hf.ne'] at timing
  linarith
theorem answer (v:ℝ) (timing:v*(5/60)=0.055+0.065+0.055+0.070+0.060) : v=3.66 := by
  have h:=average 60 0.055 0.065 0.055 0.070 0.060 v (by norm_num) timing
  norm_num at h
  linarith
#print axioms average
#print axioms answer
end PhysicsPilot.Range0051_0100.N0089
