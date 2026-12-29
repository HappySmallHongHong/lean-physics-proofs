import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Mathur, Glesk, Buis, Healthcare Technology Letters 3(2) (2016), 98–104,
DOI 10.1049/htl.2015.0023, Eq.(9) and the following sentence.
https://strathprints.strath.ac.uk/55367/1/Mathur_Glesk_Buis_IETHTL2016_thermal_time_constant_optimizing_the_skin_temperature_predictive_modelling.pdf#page=3
The published log equation is correct. Its following prose calls the slope
the time constant, but the logarithmic response slope equals −1/τ.
Positive τ makes equality to τ impossible. This companion is not counted
as a separate main proposition. -/
namespace PhysicsPilot.Corrections.C0007

theorem slope_from_equation9 (x₀ τ t₁ t₂ : ℝ) (hx₀ : 0<x₀) (ht : t₁<t₂) (hτ : 0<τ) :
    (Real.log (x₀*Real.exp (-t₂/τ))-Real.log (x₀*Real.exp (-t₁/τ)))/(t₂-t₁)
      = -1/τ := by
  rw [Real.log_mul (ne_of_gt hx₀) (Real.exp_ne_zero _),
    Real.log_mul (ne_of_gt hx₀) (Real.exp_ne_zero _),Real.log_exp,Real.log_exp]
  field_simp [ne_of_gt hτ,sub_ne_zero.mpr (Ne.symm ht.ne)]; ring

theorem printed_slope_impossible (x₀ τ t₁ t₂ : ℝ) (hx₀ : 0<x₀) (ht : t₁<t₂) (hτ : 0<τ) :
    (Real.log (x₀*Real.exp (-t₂/τ))-Real.log (x₀*Real.exp (-t₁/τ)))/(t₂-t₁)
      ≠ τ := by
  rw [slope_from_equation9 x₀ τ t₁ t₂ hx₀ ht hτ]
  have H : -1/τ<0 := div_neg_of_neg_of_pos (by norm_num) hτ
  linarith

theorem concrete_counterexample :
    (Real.log (Real.exp (-1/(2:ℝ)))-Real.log (Real.exp 0))/(1-0) = -1/2 ∧
    (Real.log (Real.exp (-1/(2:ℝ)))-Real.log (Real.exp 0))/(1-0) ≠ 2 := by
  norm_num [Real.log_exp]

#print axioms slope_from_equation9
#print axioms printed_slope_impossible
#print axioms concrete_counterexample
end PhysicsPilot.Corrections.C0007
