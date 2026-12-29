import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/2072-666X/9/4/153
Micromachines 9(4)153 §3.2 Eqs1,3. Under negligible gravity, abstract positive A,B=-c: height squared A/B*(1-exp(-2Bt)). Source model is conditional, no experiment or fabrication. -/
namespace PhysicsPilot.Range0251_0300.N0252
noncomputable def heightSq (A B t : ℝ) := A/B*(1-Real.exp (-2*B*t))
theorem bounds (A B t : ℝ) (ha:0<A) (hb:0<B) (ht:0<t) :
    0<heightSq A B t ∧ heightSq A B t<A/B ∧ heightSq A B t<2*A*t := by
  have hneg : -2*B*t<0 := by nlinarith [mul_pos hb ht]
  have he1 := Real.exp_lt_one_iff.mpr hneg
  have he0 := Real.exp_pos (-2*B*t)
  have hlin : 1-2*B*t<Real.exp (-2*B*t) := by
    have := Real.add_one_lt_exp (ne_of_lt hneg)
    linarith
  have hratio : 0<A/B := div_pos ha hb
  unfold heightSq
  constructor
  · exact mul_pos hratio (sub_pos.mpr he1)
  constructor
  · calc A/B*(1-Real.exp (-2*B*t)) < A/B*1 :=
        mul_lt_mul_of_pos_left (by linarith) hratio
         _ = A/B := by ring
  · calc A/B*(1-Real.exp (-2*B*t)) < A/B*(2*B*t) :=
          mul_lt_mul_of_pos_left (by linarith) hratio
         _ = 2*A*t := by field_simp [hb.ne']; ring
theorem monotone_time (A B s t : ℝ) (ha:0<A) (hb:0<B) (h:s<t) :
    heightSq A B s<heightSq A B t := by
  unfold heightSq
  apply mul_lt_mul_of_pos_left _ (div_pos ha hb)
  have e : Real.exp (-2*B*t)<Real.exp (-2*B*s) := Real.exp_lt_exp.mpr (by nlinarith [mul_pos hb (sub_pos.mpr h)])
  linarith
#print axioms bounds
#print axioms monotone_time
end PhysicsPilot.Range0251_0300.N0252
