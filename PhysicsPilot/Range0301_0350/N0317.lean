import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.mdpi.com/2073-8994/13/1/71
Symmetry 13(1)71 Eq22, Ferguson–Church model, substitute particle diameter d=x² and positive sqrt coefficient. Pure normalized sediment observation model. -/
namespace PhysicsPilot.Range0301_0350.N0317
noncomputable def velocity (a b c x : ℝ) := a*x^4/(b+c*x^3)
theorem denominator_positive (b c x : ℝ) (hb:0<b) (hc:0<c) (hx:0<x) :
    0<b+c*x^3 := by positivity
theorem viscous_bound (a b c x : ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (hx:0<x) :
    velocity a b c x < a*x^4/b := by
  unfold velocity
  apply (div_lt_div_iff₀ (denominator_positive b c x hb hc hx) hb).2
  nlinarith [mul_pos (by positivity : 0<a*x^4) (by positivity : 0<c*x^3)]
theorem inertial_bound (a b c x : ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (hx:0<x) :
    velocity a b c x < a*x/c := by
  unfold velocity
  apply (div_lt_div_iff₀ (denominator_positive b c x hb hc hx) hc).2
  nlinarith [mul_pos (by positivity : 0<a*x) hb]
#print axioms denominator_positive
#print axioms viscous_bound
#print axioms inertial_bound
end PhysicsPilot.Range0301_0350.N0317
