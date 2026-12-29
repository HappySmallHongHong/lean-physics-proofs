import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Mathur, Glesk, Buis, Thermal time constant: optimising the skin temperature
predictive modelling in lower limb prostheses using Gaussian processes,
Healthcare Technology Letters (2016), equations (5),(8),(9),
https://doi.org/10.1049/htl.2015.0023
Positive thermal response magnitude in first-order constant-coefficient
lumped model. This is the log-linear transformation of the source equation,
not an empirical assertion about patients. Derive slope and unique τ
from two unequal sample times. A separate note documents source prose error.
-/
namespace PhysicsPilot.Range0051_0100.N0060

noncomputable def response (x₀ τ t : ℝ) := x₀*Real.exp (-t/τ)

theorem log_response (x₀ τ t : ℝ) (hx : 0<x₀) :
    Real.log (response x₀ τ t)=Real.log x₀-t/τ := by
  unfold response
  rw [Real.log_mul (ne_of_gt hx) (Real.exp_ne_zero _),Real.log_exp]
  ring

theorem logarithmic_slope (x₀ τ t₁ t₂ : ℝ) (hx : 0<x₀) (ht : t₁≠t₂) (hτ : τ≠0) :
    (Real.log (response x₀ τ t₂)-Real.log (response x₀ τ t₁))/(t₂-t₁)= -1/τ := by
  rw [log_response _ _ _ hx,log_response _ _ _ hx]
  field_simp [sub_ne_zero.mpr (Ne.symm ht),hτ]; ring

theorem identify_tau (x₀ τ t₁ t₂ : ℝ) (hx : 0<x₀) (ht : t₁<t₂) (_hτ : 0<τ) :
    (t₂-t₁)/(Real.log (response x₀ τ t₁)-Real.log (response x₀ τ t₂))=τ := by
  rw [log_response _ _ _ hx,log_response _ _ _ hx]
  have ht' : 0<t₂-t₁ := sub_pos.mpr ht
  have H : Real.log x₀-t₁/τ-(Real.log x₀-t₂/τ)=(t₂-t₁)/τ := by ring
  rw [H]
  field_simp [ne_of_gt ht',ne_of_gt _hτ]

#print axioms log_response
#print axioms logarithmic_slope
#print axioms identify_tau
end PhysicsPilot.Range0051_0100.N0060
