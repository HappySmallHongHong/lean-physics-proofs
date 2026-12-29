import Mathlib.Tactic
/-! AAPT PhysicsBowl 2021 Q32 p.8. Sliding from rest down a 3 m tall slide at final speed 2.52 m/s.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=8
Mechanical energy fraction with potential datum at bottom; mass positive, g=10. -/
namespace PhysicsPilot.Range0101_0150.N0110
theorem mass_cancels (m g h v : ℝ) (hm:m≠0) (hg:g≠0) (hh:h≠0) :
    (m*v^2/2)/(m*g*h)=v^2/(2*g*h) := by
  field_simp; ring
theorem exam (m : ℝ) (hm : 0<m) :
    100*(m*(252/100)^2/2)/(m*10*3)=1323/125 := by
  have h := mass_cancels m 10 3 (252/100) (ne_of_gt hm) (by norm_num) (by norm_num)
  calc
    100*(m*(252/100)^2/2)/(m*10*3) = 100*((m*(252/100)^2/2)/(m*10*3)) := by ring
    _ = 1323/125 := by rw [h]; norm_num
#print axioms mass_cancels
#print axioms exam
end PhysicsPilot.Range0101_0150.N0110
