import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/2076-3417/14/1/65
Applied Sciences 14(1)65 Eq3 modified Halsey food moisture isotherm logRh=−exp(a+bT) M^(-c). Conditional empirical form, source reports poor fit. -/
namespace PhysicsPilot.Range0251_0300.N0275
noncomputable def logRh (a b c T M : ℝ) := -Real.exp (a+b*T)*M^(-c)
theorem temperature_ratio (a b c T U M : ℝ) (hM:0<M) :
    logRh a b c T M/logRh a b c U M=Real.exp (b*(T-U)) := by
  have h : M^(-c)≠0 := (Real.rpow_pos_of_pos hM _).ne'
  unfold logRh
  rw [show b*(T-U)=(a+b*T)-(a+b*U) by ring,Real.exp_sub]
  field_simp [h,Real.exp_ne_zero _]; ring
theorem moisture_order (a b c T M N : ℝ) (hc:0<c) (hM:0<M) (hMN:M<N) :
    logRh a b c T M<logRh a b c T N := by
  unfold logRh
  exact mul_lt_mul_of_neg_left (Real.rpow_lt_rpow_of_neg hM hMN (neg_neg_of_pos hc)) (neg_neg_of_pos (Real.exp_pos _))
#print axioms temperature_ratio
#print axioms moisture_order
end PhysicsPilot.Range0251_0300.N0275
