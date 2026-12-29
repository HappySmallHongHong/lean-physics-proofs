import Mathlib.Tactic
/- Source: https://www.mdpi.com/1996-1944/3/1/585
Materials 3(1)585 Eq12 real positive dielectric constituents. Set a,b their positive cube roots and q a volume fraction in [0,1]. Exact normalized cube-root mixture; no physical materials design. -/
namespace PhysicsPilot.Range0251_0300.N0280
def mix (a b q : ℝ) := ((1-q)*a+q*b)^3
theorem linear_bound (a b q : ℝ) (ha:0≤a) (hb:0≤b) (hq:0≤q) (hq1:q≤1) :
    mix a b q ≤ (1-q)*a^3+q*b^3 := by
  have h : (1-q)*a^3+q*b^3-mix a b q=q*(1-q)*(a-b)^2*((2-q)*a+(1+q)*b) := by unfold mix; ring
  rw [← sub_nonneg,h]
  exact mul_nonneg (mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hq1)) (sq_nonneg _))
    (add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg (by linarith) hb))
theorem strict_bound (a b q : ℝ) (ha:0<a) (hb:0<b) (hq:0<q) (hq1:q<1) (hne:a≠b) :
    mix a b q < (1-q)*a^3+q*b^3 := by
  have h : (1-q)*a^3+q*b^3-mix a b q=q*(1-q)*(a-b)^2*((2-q)*a+(1+q)*b) := by unfold mix; ring
  apply sub_pos.mp
  rw [h]
  exact mul_pos (mul_pos (mul_pos hq (sub_pos.mpr hq1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    (add_pos (mul_pos (by linarith) ha) (mul_pos (by linarith) hb))
#print axioms linear_bound
#print axioms strict_bound
end PhysicsPilot.Range0251_0300.N0280
