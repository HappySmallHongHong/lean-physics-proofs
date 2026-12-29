import Mathlib.Tactic
/-! Water 15 (2023) 1184, Eq.(1), Pingtung plain aquifer electrical resistivity.
https://www.mdpi.com/2073-4441/15/6/1184
ρ=α ρw φ^(-n) S^(-m). Fixed positive α,ρw,φ; saturation exponent m>0
and 0<S≤1 physically (the mathematical theorem extends to all positive S). Mathematical time-lapse ratio not field validation. -/
namespace PhysicsPilot.Range0101_0150.N0120
noncomputable def rho (a rw phi n m S : ℝ) : ℝ := a*rw*phi^(-n)*S^(-m)
theorem decrease (a rw phi n m S U : ℝ) (ha:0<a) (hw:0<rw) (hp:0<phi) (hm:0<m)
    (hS:0<S) (hSU:S<U) :
    rho a rw phi n m U<rho a rw phi n m S := by
  have hpow := Real.rpow_lt_rpow_of_exponent_neg hS hSU (neg_lt_zero.mpr hm)
  unfold rho
  exact mul_lt_mul_of_pos_left hpow (by positivity)
theorem saturated_ratio (a rw phi n m S : ℝ) (ha:0<a) (hw:0<rw) (hp:0<phi) :
    rho a rw phi n m S/rho a rw phi n m 1=S^(-m) := by
  unfold rho
  rw [Real.one_rpow]
  have h:0<a*rw*phi^(-n) := by positivity
  rw [mul_one, mul_div_cancel_left₀ _ (ne_of_gt h)]
#print axioms decrease
#print axioms saturated_ratio
end PhysicsPilot.Range0101_0150.N0120
