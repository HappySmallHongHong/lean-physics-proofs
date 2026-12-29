import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.mdpi.com/2072-666X/15/6/755
Micromachines 15(6)755 Eq1. Empirical water electrolyte conductivity, substitute c=x² with x≥0. Shape of this formula only, not universal high-concentration behavior. -/
namespace PhysicsPilot.Range0301_0350.N0315
noncomputable def sigma (a b x : ℝ) := x^2*(a-b*x)
theorem physical_domain (a b x : ℝ) (_ha:0<a) (hb:0<b) (hx:0<x) :
    0<sigma a b x ↔ x<a/b := by
  unfold sigma
  have hp:0<x^2:=by positivity
  rw [mul_pos_iff_of_pos_left hp,lt_div_iff₀ hb]
  constructor <;> intro h <;> nlinarith
theorem stationary_max (a b x : ℝ) (_ha:0<a) (hb:0<b) (_hx:0≤x) :
    sigma a b (2*a/(3*b))-sigma a b x=(b*x+a/3)*(x-2*a/(3*b))^2 := by
  unfold sigma
  field_simp [hb.ne']
  ring
theorem global_max (a b x : ℝ) (ha:0<a) (hb:0<b) (hx:0≤x) :
    sigma a b x≤sigma a b (2*a/(3*b)) := by
  have h:=stationary_max a b x ha hb hx
  have hp:0≤(b*x+a/3)*(x-2*a/(3*b))^2:=by positivity
  linarith
#print axioms physical_domain
#print axioms stationary_max
#print axioms global_max
end PhysicsPilot.Range0301_0350.N0315
