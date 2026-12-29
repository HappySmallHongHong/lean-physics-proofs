import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.mdpi.com/2079-6412/11/12/1465
Coatings 11(12)1465 Eqs16/17. Two-reflectance art-print model; specialize empirical exponent n=2, use nonnegative square-root reflectance coordinates. -/
namespace PhysicsPilot.Range0301_0350.N0312
noncomputable def yn2 (a x y : ℝ) := ((1-a)*x+a*y)^2
noncomputable def linear (a x y : ℝ) := (1-a)*x^2+a*y^2
theorem correction_exact (a x y : ℝ) : linear a x y-yn2 a x y=a*(1-a)*(x-y)^2 := by
  unfold linear yn2; ring
theorem darker (a x y : ℝ) (ha:0<a) (hb:a<1) (hxy:x≠y) :
    yn2 a x y<linear a x y := by
  have hp:0<a*(1-a)*(x-y)^2:=mul_pos (mul_pos ha (sub_pos.mpr hb)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith [correction_exact a x y]
theorem coverage_endpoints (x y : ℝ) : yn2 0 x y=x^2 ∧ yn2 1 x y=y^2 := by
  constructor <;> simp [yn2]
#print axioms correction_exact
#print axioms darker
#print axioms coverage_endpoints
end PhysicsPilot.Range0301_0350.N0312
