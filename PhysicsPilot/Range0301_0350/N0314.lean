import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.mdpi.com/2306-5338/9/11/206
Hydrology 9(11)206 Eq12. Empirical cubic exponent for positive annual heat index; exact decimal coefficient variant as printed. Mathematical shape only. -/
namespace PhysicsPilot.Range0301_0350.N0314
noncomputable def exponent (x : ℝ) := (675/1000000000)*x^3-(771/10000000)*x^2+(1791/100000)*x+49239/100000
theorem derivative_factor_positive (x : ℝ) :
    0<(2025/1000000000:ℝ)*x^2-(1542/10000000)*x+1791/100000 := by
  nlinarith [sq_nonneg (x-38)]
theorem increasing (x y : ℝ) (hxy:x<y) :
    exponent x<exponent y := by
  have he: exponent y-exponent x=(y-x)*((675/1000000000)*(x^2+x*y+y^2)-(771/10000000)*(x+y)+1791/100000) := by unfold exponent; ring
  have hp:0<(675/1000000000:ℝ)*(x^2+x*y+y^2)-(771/10000000)*(x+y)+1791/100000:=by
    nlinarith [sq_nonneg (x+y-76),sq_nonneg (x-y)]
  linarith [mul_pos (sub_pos.mpr hxy) hp]
theorem positive_index (x : ℝ) (hx:0<x) : 0<exponent x := by
  have h:=increasing 0 x hx
  norm_num [exponent] at h ⊢
  linarith
#print axioms derivative_factor_positive
#print axioms increasing
#print axioms positive_index
end PhysicsPilot.Range0301_0350.N0314
