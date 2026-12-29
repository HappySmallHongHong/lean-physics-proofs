import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/- Source: https://www.mdpi.com/2073-4360/15/2/257
Polymers 15(2)257 §§2.4.1 Eq4–7. Positive single-mode decrement d and m cycles, no actual damper design. -/
namespace PhysicsPilot.Range0201_0250.N0249
noncomputable def estimate (m d : ℝ) := d/Real.sqrt ((2*Real.pi*m)^2+d^2)
theorem cycle_invariance (m d : ℝ) (hm:0<m) :
    estimate m (m*d)=estimate 1 d := by
  have he : (2*Real.pi*m)^2+(m*d)^2 = m^2*((2*Real.pi)^2+d^2) := by ring
  unfold estimate
  rw [he,Real.sqrt_mul (sq_nonneg m),Real.sqrt_sq hm.le]
  simp only [mul_one]
  field_simp
  ring
theorem wrong_cycle_overestimates (m d : ℝ) (hm:1<m) (hd:0<d) :
    estimate m (m*d)<estimate 1 (m*d) := by
  have hp : 0<Real.pi := Real.pi_pos
  unfold estimate
  simp only [mul_one]
  apply div_lt_div_of_pos_left (mul_pos (lt_trans zero_lt_one hm) hd) (by positivity)
  apply Real.sqrt_lt_sqrt (by positivity)
  have h : 2*Real.pi < 2*Real.pi*m := by nlinarith [mul_pos hp (sub_pos.mpr hm)]
  have hsq := pow_lt_pow_left₀ h (by positivity : 0≤2*Real.pi) (by norm_num : 2 ≠ 0)
  linarith
#print axioms cycle_invariance
#print axioms wrong_cycle_overestimates
end PhysicsPilot.Range0201_0250.N0249
