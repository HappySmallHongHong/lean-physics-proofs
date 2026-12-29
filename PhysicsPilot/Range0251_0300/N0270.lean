import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/2571-6182/7/2/23
Plasma 7(2)23 Eqs27–29 centered pseudo-Voigt Gaussian/Lorentzian sum. Special case common half-width h>0; after scaling each peak to its central amplitude A,B>0. Not Voigt convolution. -/
namespace PhysicsPilot.Range0251_0300.N0270
noncomputable def shape (A B h x : ℝ) := A*Real.exp (-Real.log 2*(x/h)^2)+B/(1+(x/h)^2)
theorem symmetric (A B h x : ℝ) : shape A B h (-x)=shape A B h x := by
  unfold shape
  rw [neg_div,neg_sq]
theorem exact_half_width (A B h : ℝ) (hh:0<h) : shape A B h h=shape A B h 0/2 := by
  unfold shape
  rw [div_self hh.ne']
  norm_num
  rw [Real.exp_neg,Real.exp_log (by norm_num : 0<(2:ℝ))]
  ring
theorem strict_positive_side (A B h x y : ℝ) (hA:0<A) (hB:0<B) (hh:0<h) (hx:0≤x) (hxy:x<y) :
    shape A B h y<shape A B h x := by
  have hq : x/h<y/h := div_lt_div_of_pos_right hxy hh
  have hsq : (x/h)^2<(y/h)^2 := pow_lt_pow_left₀ hq (div_nonneg hx hh.le) (by norm_num : 2≠0)
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.exp (-Real.log 2*(y/h)^2)<Real.exp (-Real.log 2*(x/h)^2) := by
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos hl (sub_pos.mpr hsq)]
  unfold shape
  exact add_lt_add (mul_lt_mul_of_pos_left he hA) (div_lt_div_of_pos_left hB (by positivity) (by linarith))
#print axioms symmetric
#print axioms exact_half_width
#print axioms strict_positive_side
end PhysicsPilot.Range0251_0300.N0270
