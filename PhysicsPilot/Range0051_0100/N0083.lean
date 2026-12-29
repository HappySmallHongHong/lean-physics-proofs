import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Design and validation of a low-cost open-source impedance based quartz
crystal microbalance for electrochemical research (2022), Eq. 2.
https://pmc.ncbi.nlm.nih.gov/articles/PMC9672453/
Kanazawa–Gordon frequency shift for Newtonian liquid. Fixed positive
quartz/frequency prefactor and denominator; model identifies the product of
density and viscosity, not each factor alone. -/
namespace PhysicsPilot.Range0051_0100.N0083
noncomputable def shift (f₀ ρq Gq η ρ : ℝ) :=
  -(f₀*Real.sqrt f₀)*Real.sqrt (η*ρ/(Real.pi*ρq*Gq))

theorem product_identifiable (f₀ ρq Gq η₁ ρ₁ η₂ ρ₂ : ℝ)
    (hf : 0<f₀) (hq : 0<ρq) (hG : 0<Gq)
    (h₁ : 0≤η₁*ρ₁) (h₂ : 0≤η₂*ρ₂) :
    shift f₀ ρq Gq η₁ ρ₁=shift f₀ ρq Gq η₂ ρ₂ ↔ η₁*ρ₁=η₂*ρ₂ := by
  have hD : 0<Real.pi*ρq*Gq := by positivity
  have hF : 0<f₀*Real.sqrt f₀ := by positivity
  unfold shift
  constructor
  · intro H
    have Hs := mul_left_cancel₀ (neg_ne_zero.mpr (ne_of_gt hF)) H
    have Hsq := congrArg (fun v : ℝ => v^2) Hs
    dsimp at Hsq
    rw [Real.sq_sqrt (div_nonneg h₁ hD.le),Real.sq_sqrt (div_nonneg h₂ hD.le)] at Hsq
    exact (div_left_inj' (ne_of_gt hD)).mp Hsq
  · intro H
    rw [H]

theorem distinct_indistinguishable (f₀ ρq Gq η ρ c : ℝ)
    (hf : 0<f₀) (hq : 0<ρq) (hG : 0<Gq)
    (hη : 0<η) (hρ : 0<ρ) (hc : 0<c) (hc' : c≠1) :
    c*η≠η ∧ ρ/c≠ρ ∧
    shift f₀ ρq Gq (c*η) (ρ/c)=shift f₀ ρq Gq η ρ := by
  refine ⟨?_,?_,?_⟩
  · intro H
    have E : c*η=1*η := by simpa using H
    exact hc' (mul_right_cancel₀ (ne_of_gt hη) E)
  · intro H
    have E := (div_eq_iff (ne_of_gt hc)).mp H
    have E' : ρ*1=ρ*c := by simpa using E
    exact hc' (mul_left_cancel₀ (ne_of_gt hρ) E').symm
  · apply (product_identifiable _ _ _ _ _ _ _ hf hq hG (by positivity) (by positivity)).2
    field_simp [ne_of_gt hc]
    ring

#print axioms product_identifiable
#print axioms distinct_indistinguishable
end PhysicsPilot.Range0051_0100.N0083
