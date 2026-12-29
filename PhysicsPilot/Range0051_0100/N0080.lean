import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Electronics 12 (2023) 2188, Eqs 3 and 6, DOI 10.3390/electronics12102188.
Constant beta NTC resistance model, absolute temperatures, exact two-point
beta recovery, baseline-independent identification, negative temperature slope. -/
namespace PhysicsPilot.Range0051_0100.N0080
noncomputable def resistance (R₀ β T₀ T : ℝ) :=
  R₀*Real.exp (β*(1/T-1/T₀))

theorem resistance_decreases (R₀ β T₀ T₁ T₂ : ℝ) (hR : 0<R₀)
    (hb : 0<β) (hT : 0<T₁) (h : T₁<T₂) :
    resistance R₀ β T₀ T₂ < resistance R₀ β T₀ T₁ := by
  unfold resistance
  apply mul_lt_mul_of_pos_left _ hR
  apply Real.exp_lt_exp.mpr
  apply mul_lt_mul_of_pos_left _ hb
  exact sub_lt_sub_right (one_div_lt_one_div_of_lt hT h) _

theorem log_ratio (R₀ β T₀ T₁ T₂ : ℝ) (hR : 0<R₀) :
    Real.log (resistance R₀ β T₀ T₂/resistance R₀ β T₀ T₁)=
      β*(1/T₂-1/T₁) := by
  have H (T : ℝ) : resistance R₀ β T₀ T≠0 := by
    unfold resistance
    positivity
  rw [Real.log_div (H _) (H _)]
  unfold resistance
  rw [Real.log_mul (ne_of_gt hR) (Real.exp_ne_zero _),
      Real.log_mul (ne_of_gt hR) (Real.exp_ne_zero _),Real.log_exp,Real.log_exp]
  ring

theorem recover_beta (R₀ β T₀ T₁ T₂ : ℝ) (hR : 0<R₀)
    (h₁ : 0<T₁) (h : T₁<T₂) :
    Real.log (resistance R₀ β T₀ T₂/resistance R₀ β T₀ T₁)/
      (1/T₂-1/T₁)=β := by
  rw [log_ratio _ _ _ _ _ hR]
  have H : 1/T₂-1/T₁≠0 := ne_of_lt (sub_neg.mpr (one_div_lt_one_div_of_lt h₁ h))
  exact (mul_div_cancel_right₀ β H)

#print axioms resistance_decreases
#print axioms log_ratio
#print axioms recover_beta
end PhysicsPilot.Range0051_0100.N0080
