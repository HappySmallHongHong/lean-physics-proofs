import Mathlib.Tactic
/-! AAPT PhysicsBowl 2022 Q35, p.7. Two thin convex lenses, signed image distance, first virtual image used as second object. Separation 10 cm, f1=10 cm, f2=12 cm, object 5 cm.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=7 -/
namespace PhysicsPilot.Range0051_0100.N0091
theorem intermediate (s f y : ℝ) (hn:s≠f) (lens:f*(s+y)=s*y) :
    y=f*s/(s-f) := by
  apply (eq_div_iff (sub_ne_zero.mpr hn)).2
  linarith
theorem cascade (s f₁ f₂ L y₁ s₂ y₂:ℝ)
    (h:s≠f₁) (h₂:s₂≠f₂) (lens₁:f₁*(s+y₁)=s*y₁)
    (object₂:s₂=L-y₁) (lens₂:f₂*(s₂+y₂)=s₂*y₂) :
    y₂=f₂*(L-f₁*s/(s-f₁))/(L-f₁*s/(s-f₁)-f₂) := by
  rw [intermediate s₂ f₂ y₂ h₂ lens₂,object₂,intermediate s f₁ y₁ h lens₁]
theorem answer (y₁ s₂ y₂:ℝ) (lens₁:10*(5+y₁)=5*y₁)
    (object₂:s₂=10-y₁) (lens₂:12*(s₂+y₂)=s₂*y₂) :
    y₁= -10 ∧ s₂=20 ∧ y₂=30 := by
  have h₁:y₁= -10 := by linarith
  have h₂:s₂=20 := by linarith
  rw [h₂] at lens₂
  exact ⟨h₁,h₂,by linarith⟩
#print axioms intermediate
#print axioms cascade
#print axioms answer
end PhysicsPilot.Range0051_0100.N0091
