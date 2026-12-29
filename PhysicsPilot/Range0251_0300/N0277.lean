import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.mdpi.com/2311-5521/7/8/261
Fluids 7(8)261 Eqs6–7 equilibrium suspension model. Dimensionless heights z,b in (0,1) and positive Rouse exponent p. Generic concentration profile only, no hydraulic system control. -/
namespace PhysicsPilot.Range0251_0300.N0277
noncomputable def conc (C b p z : ℝ) := C*(((1-z)/z)*(b/(1-b)))^p
theorem reference (C b p : ℝ) (hb:0<b) (hb1:b<1) : conc C b p b=C := by
  have h : (1-b)/b*(b/(1-b))=1 := by field_simp [hb.ne',sub_ne_zero.mpr (ne_of_gt hb1)]
  simp [conc,h]
theorem decreases (C b p x y : ℝ) (hC:0<C) (hb:0<b) (hb1:b<1) (hp:0<p)
    (hx:0<x) (hxy:x<y) (hy:y<1) : conc C b p y < conc C b p x := by
  have hy0 := lt_trans hx hxy
  have h : (1-y)/y<(1-x)/x := by
    apply (div_lt_div_iff₀ hy0 hx).2
    nlinarith
  have hpos:0<b/(1-b):=div_pos hb (sub_pos.mpr hb1)
  unfold conc
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (mul_nonneg (div_nonneg (sub_nonneg.mpr hy.le) hy0.le) hpos.le) (mul_lt_mul_of_pos_right h hpos) hp) hC
#print axioms reference
#print axioms decreases
end PhysicsPilot.Range0251_0300.N0277
