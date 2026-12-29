import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/2072-4292/15/8/2195
Remote Sensing 15(8)2195 Eq2, abstract normalized porosity parameter x=1.209φ^(2/3) with 0<x<1. Passive lunar mineral reflectance model; no hardware. -/
namespace PhysicsPilot.Range0251_0300.N0273
noncomputable def key (x : ℝ) := -Real.log (1-x)/x
theorem bounds (x : ℝ) (hx:0<x) (hx1:x<1) : 1<key x ∧ key x<1/(1-x) := by
  have hp : 0<1-x := sub_pos.mpr hx1
  have h : Real.log (1-x)< -x := by
    have h := Real.log_lt_sub_one_of_pos hp (by linarith : 1-x≠1)
    linarith
  constructor
  · unfold key
    apply (lt_div_iff₀ hx).2
    linarith
  · have hq : 1/(1-x)>1 := (lt_div_iff₀ hp).2 (by linarith)
    have hl := Real.log_lt_sub_one_of_pos (div_pos zero_lt_one hp) (ne_of_gt hq)
    rw [Real.log_div one_ne_zero hp.ne',Real.log_one,zero_sub] at hl
    have hh : 1/(1-x)-1=x/(1-x) := by field_simp [hp.ne']
    rw [hh] at hl
    unfold key
    calc -Real.log (1-x)/x < (x/(1-x))/x := div_lt_div_of_pos_right hl hx
         _ = 1/(1-x) := by field_simp [hx.ne',hp.ne']; ring
#print axioms bounds
end PhysicsPilot.Range0251_0300.N0273
