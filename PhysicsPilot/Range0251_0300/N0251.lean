import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/1996-1944/13/18/4057
Materials 13(18)4057 Eq1. Homogeneous semi-infinite ideal pulsed heat diffusion, same positive time, common prefactor A>0, z1<z2 nonnegative. No coating instrument or material-design claim. -/
namespace PhysicsPilot.Range0251_0300.N0251
noncomputable def temperature (A a t z : ℝ) := A*Real.exp (-(z^2)/(4*a*t))
theorem log_ratio (A a t x y : ℝ) (hA:0<A) :
    Real.log (temperature A a t x / temperature A a t y) =
      (y^2-x^2)/(4*a*t) := by
  unfold temperature
  rw [Real.log_div (mul_ne_zero hA.ne' (Real.exp_ne_zero _))
    (mul_ne_zero hA.ne' (Real.exp_ne_zero _)),
    Real.log_mul hA.ne' (Real.exp_ne_zero _),
    Real.log_mul hA.ne' (Real.exp_ne_zero _),Real.log_exp,Real.log_exp]
  ring
theorem diffusivity_inverse (A a t x y : ℝ)
    (hA:0<A) (ha:0<a) (ht:0<t) (hx:0≤x) (hxy:x<y) :
    a=(y^2-x^2)/(4*t*Real.log (temperature A a t x / temperature A a t y)) := by
  have hs : 0<y^2-x^2 := sub_pos.mpr (pow_lt_pow_left₀ hxy hx (by norm_num : 2 ≠ 0))
  have hden : 0<4*a*t := by positivity
  have hl := log_ratio A a t x y hA
  have hp : 0<Real.log (temperature A a t x / temperature A a t y) := by rw [hl]; positivity
  rw [hl]
  field_simp [ne_of_gt hs,ne_of_gt ha,ne_of_gt ht]
  ring
#print axioms log_ratio
#print axioms diffusivity_inverse
end PhysicsPilot.Range0251_0300.N0251
