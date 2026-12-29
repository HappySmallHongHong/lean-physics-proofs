import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic
/-! AAPT PhysicsBowl 2024 Q50, p.11. Ideal exponential mean particle population,
positive decay time constant τ, initially10000, another10000 added after τ.
The model is deterministic expectation of exponential decay, not stochastic
event counts or any material-handling instructions.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=11 -/
namespace PhysicsPilot.Range0051_0100.N0054
theorem answer (τ t:ℝ) (hτ:0<τ)
    (h:(10000*Real.exp (-1)+10000)*Real.exp (-(t/τ))=10000) :
    t=τ*Real.log (1+Real.exp (-1)) ∧ 1/4<t/τ ∧ t/τ<3/8 := by
  have he : 0<Real.exp (t/τ) := Real.exp_pos _
  rw [Real.exp_neg (t/τ), mul_inv_eq_iff_eq_mul₀ he.ne'] at h
  have hh : Real.exp (t/τ)=1+Real.exp (-1) := by
    linarith
  have hlog : t/τ=Real.log (1+Real.exp (-1)) := by
    rw [←hh,Real.log_exp]
  have ht : t=τ*Real.log (1+Real.exp (-1)) := by
    have h' := (div_eq_iff hτ.ne').mp hlog
    simpa [mul_comm] using h'
  have hep:0<Real.exp (-1) := Real.exp_pos _
  have hlo : (1/3:ℝ)<Real.exp (-1) := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    apply (lt_div_iff₀ (Real.exp_pos 1)).2
    linarith [Real.exp_one_lt_d9]
  have hhi : Real.exp (-1)<3/8 := by
    rw [Real.exp_neg]
    apply (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).2
    linarith [Real.exp_one_gt_d9]
  have hL := Real.one_sub_inv_le_log_of_pos (by positivity : 0<1+Real.exp (-1))
  have hU := Real.log_le_sub_one_of_pos (by positivity : 0<1+Real.exp (-1))
  have hInv : (1+Real.exp (-1))⁻¹<3/4 := by
    apply (inv_lt_iff_one_lt_mul₀ (by positivity)).2
    linarith
  exact ⟨ht,by linarith,by linarith⟩
#print axioms answer
end PhysicsPilot.Range0051_0100.N0054
