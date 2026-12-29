import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/2076-3417/14/1/65
Applied Sciences 14(1)65 Eq2, modified Chung–Pfost ln Rh=-a/(T+b)*exp(-c M), positive scale. The paper prefers Oswin empirically; these are conditional consequences only. -/
namespace PhysicsPilot.Range0251_0300.N0264
noncomputable def logHumidity (a b c T M : ℝ) := -a/(T+b)*Real.exp (-c*M)
theorem temperature_elimination (a b c T U M : ℝ) (hT:0<T+b) (hU:0<U+b) :
    (T+b)*logHumidity a b c T M = (U+b)*logHumidity a b c U M := by
  unfold logHumidity
  field_simp [hT.ne',hU.ne']; ring
theorem moisture_change (a b c T M N : ℝ) (ha:0<a) (hc:0<c) (hT:0<T+b) (hmn:M<N) :
    logHumidity a b c T M < logHumidity a b c T N := by
  unfold logHumidity
  have e : Real.exp (-c*N)<Real.exp (-c*M) := Real.exp_lt_exp.mpr (by nlinarith [mul_pos hc (sub_pos.mpr hmn)])
  have hn : -a/(T+b)<0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha) hT
  exact mul_lt_mul_of_neg_left e hn
theorem moisture_unique (a b c T M N : ℝ) (ha:0<a) (hc:0<c) (hT:0<T+b)
    (heq:logHumidity a b c T M=logHumidity a b c T N) : M=N := by
  by_contra h
  rcases lt_or_gt_of_ne h with hh|hh
  · have e := moisture_change a b c T M N ha hc hT hh
    linarith
  · have e := moisture_change a b c T N M ha hc hT hh
    linarith
#print axioms temperature_elimination
#print axioms moisture_change
#print axioms moisture_unique
end PhysicsPilot.Range0251_0300.N0264
