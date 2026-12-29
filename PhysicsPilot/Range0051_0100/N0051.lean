import Mathlib.Tactic
/-! AAPT PhysicsBowl 2024 Q33, exam p.7. Civilian motorsport ideal model:
starting from rest, constant acceleration17 m/s² over402 m, then deceleration
6.10 m/s² over350 m. Textbook energy/kinematic squared-speed relations assumed.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=7 -/
namespace PhysicsPilot.Range0051_0100.N0051
theorem two_stage (u v a b d e:ℝ)
    (h1:u^2=2*a*d) (h2:v^2=u^2-2*b*e) :
    v^2=2*(a*d-b*e) := by linarith
theorem answer (u v:ℝ) (hv:0≤v) (h1:u^2=2*17*402)
    (h2:v^2=u^2-2*6.1*350) : v^2=9398 ∧ 96.85<v ∧ v<96.95 := by
  have hs:v^2=9398 := by linarith
  refine ⟨hs,?_,?_⟩
  · by_contra! h
    have h' : v^2≤(96.85:ℝ)^2 := pow_le_pow_left₀ hv h 2
    linarith
  · by_contra! h
    have h' : (96.95:ℝ)^2≤v^2 := pow_le_pow_left₀ (by norm_num) h 2
    linarith
#print axioms two_stage
#print axioms answer
end PhysicsPilot.Range0051_0100.N0051
