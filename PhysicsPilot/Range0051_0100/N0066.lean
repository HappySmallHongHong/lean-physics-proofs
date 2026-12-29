import Mathlib.Tactic
/-! AAPT 2023 PhysicsBowl Q18 p.5. Ideal free fall from rest in air over 5m,
then ideal constant downward speed through water. Total duration 5s, g=10.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=5 -/
namespace PhysicsPilot.Range0051_0100.N0066
theorem answer (ta tw v depth:ℝ) (hta:0≤ta)
    (hair:5*ta^2=5) (hv:v=10*ta) (ht:ta+tw=5) (hw:depth=v*tw) :
    ta=1 ∧ v=10 ∧ tw=4 ∧ depth=40 := by
  have hsq:ta^2=1^2 := by linarith
  have ha := (sq_eq_sq₀ hta (show (0:ℝ)≤1 by norm_num)).mp hsq
  have h1:v=10 := by linarith
  have h2:tw=4 := by linarith
  refine ⟨ha,h1,h2,?_⟩
  rw [h1,h2] at hw
  norm_num at hw
  exact hw
#print axioms answer
end PhysicsPilot.Range0051_0100.N0066
