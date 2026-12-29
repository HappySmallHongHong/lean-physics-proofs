import Mathlib.Tactic
/-! AAPT PhysicsBowl 2022 Q31, p.7. Ideal shower drops with uniform interval τ, first fall time 2τ, second fall τ. Both begin at rest.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=7 -/
namespace PhysicsPilot.Range0051_0100.N0090
theorem second_position (g τ h y : ℝ)
    (first:h=g*(2*τ)^2/2) (second:y=g*τ^2/2) :
    y=h/4 := by nlinarith
theorem answer (τ y:ℝ) (hτ:0≤τ) (first:2.45=10*(2*τ)^2/2) (second:y=10*τ^2/2) :
    τ=0.35 ∧ y=0.6125 := by
  have hs : τ^2=(0.35:ℝ)^2 := by nlinarith
  have ht := (sq_eq_sq₀ hτ (by norm_num)).1 hs
  exact ⟨ht,by rw [ht] at second; linarith⟩
#print axioms second_position
#print axioms answer
end PhysicsPilot.Range0051_0100.N0090
