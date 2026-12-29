import Mathlib.Tactic
/-! AAPT PhysicsBowl 2022 Q18, p.5. Ideal release from rest, last one second covers 3/4 of distance; positive total time and last-second constraint.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=5 -/
namespace PhysicsPilot.Range0051_0100.N0086
theorem time_height (t h : ℝ) (ht : 1≤t)
    (fall:h=5*t^2) (last:5*t^2-5*(t-1)^2=3*h/4) :
    t=2 ∧ h=20 := by
  have htq : (t-2)*(3*t-2)=0 := by nlinarith [fall,last]
  rcases mul_eq_zero.mp htq with hz|hz
  · have h2:t=2 := by linarith
    exact ⟨h2,by rw [h2] at fall; linarith⟩
  · exfalso; linarith
theorem witness : ∃ t h:ℝ, 1≤t ∧ h=5*t^2 ∧ 5*t^2-5*(t-1)^2=3*h/4 := by
  exact ⟨2,20,by norm_num,by norm_num,by norm_num⟩
#print axioms time_height
#print axioms witness
end PhysicsPilot.Range0051_0100.N0086
