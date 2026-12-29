import Mathlib.Tactic
/-! AAPT 2023 PhysicsBowl Q39 p.8. Ideal-gas mixing at common fixed
temperature, complete transfer, rigid final 30L volume. Partial-pressure
identities and sum law are conditional assumptions. No actual gas-handling advice.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=8 -/
namespace PhysicsPilot.Range0051_0100.N0073
theorem mixture (p₁ p₂ V₁ V₂ q₁ q₂ P:ℝ) (hv:0<V₂)
    (h₁:q₁*V₂=p₁*V₁) (h₂:q₂*V₂=p₂*V₂) (hs:P=q₁+q₂) :
    P=p₁*V₁/V₂+p₂ := by
  have a: q₁=p₁*V₁/V₂ := (eq_div_iff hv.ne').2 h₁
  have b: q₂=p₂ := mul_right_cancel₀ hv.ne' h₂
  rw [hs,a,b]
theorem answer (q₁ q₂ P:ℝ) (h₁:q₁*30=0.30*20) (h₂:q₂*30=0.60*30)
    (hs:P=q₁+q₂) : q₁=0.20 ∧ q₂=0.60 ∧ P=0.80 := by
  constructor
  · linarith
  constructor <;> linarith
#print axioms mixture
#print axioms answer
end PhysicsPilot.Range0051_0100.N0073
