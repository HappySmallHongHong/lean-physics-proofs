import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/1424-8220/17/2/368
Sensors 17(2)368 Eqs1,2 empirical psychrometer model. The positive saturation
values at wet/dry temperature are explicit abstract inputs; positive
coefficient A,P and wet-bulb depression d≥0. No instrument operation. -/
namespace PhysicsPilot.Range0251_0300.N0300
noncomputable def humidity (sw sd A P d : ℝ) := (sw-A*P*d)/sd
theorem positivity_and_bounds (sw sd A P d : ℝ) (hsw:0<sw) (hsd:sw≤sd)
    (hA:0<A) (hP:0<P) (hd:0≤d) :
    (0<humidity sw sd A P d ↔ d<sw/(A*P)) ∧ humidity sw sd A P d≤1 := by
  have hsd0:0<sd:=lt_of_lt_of_le hsw hsd
  have hAP:0<A*P:=by positivity
  unfold humidity
  constructor
  · rw [div_pos_iff_of_pos_right hsd0,sub_pos,lt_div_iff₀ hAP,mul_comm]
  · apply (div_le_iff₀ hsd0).2
    nlinarith [mul_nonneg hAP.le hd]
theorem coefficient_inverse (sw sd A P d RH : ℝ) (hsd:0<sd) (hP:0<P) (hd:0<d)
    (he:humidity sw sd A P d=RH) : A=(sw-RH*sd)/(P*d) := by
  have h1:= (div_eq_iff hsd.ne').1 he
  apply (eq_div_iff (by positivity : P*d≠0)).2
  nlinarith
#print axioms positivity_and_bounds
#print axioms coefficient_inverse
end PhysicsPilot.Range0251_0300.N0300
