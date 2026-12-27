import Mathlib.Tactic
/-! Polymers 14 (2022) 2630, Eq.(2)-(3), isothermal ECTFE crystallization.
https://www.mdpi.com/2073-4360/14/13/2630
Conditional Avrami equation X(t)=1-exp(-Z t^n), positive Z,n and elapsed t≥0.
Source notes deviations late in crystallization; only the ideal fit, not empirical accuracy. -/
namespace PhysicsBatch07.AvramiECTFEHalfTime
noncomputable def fraction (Z n t : ℝ) : ℝ := 1-Real.exp (-Z*t^n)
theorem strict_growth (Z n t u : ℝ) (hZ:0<Z) (hn:0<n) (ht:0≤t) (hu:t<u) :
    fraction Z n t < fraction Z n u := by
  have hp := Real.rpow_lt_rpow ht hu hn
  have he := Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hp (neg_lt_zero.mpr hZ))
  unfold fraction
  linarith
theorem log_linear (Z n t : ℝ) (hZ:0<Z) (ht:0<t) :
    Real.log (-Real.log (1-fraction Z n t))=Real.log Z+n*Real.log t := by
  have hpow : 0<t^n := Real.rpow_pos_of_pos ht n
  unfold fraction
  rw [show 1-(1-Real.exp (-Z*t^n))=Real.exp (-Z*t^n) by ring, Real.log_exp]
  rw [show -(-Z*t^n)=Z*t^n by ring,Real.log_mul (ne_of_gt hZ) (ne_of_gt hpow),Real.log_rpow ht]
theorem half_equiv (Z n t : ℝ) : fraction Z n t=1/2 ↔ Z*t^n=Real.log 2 := by
  unfold fraction
  constructor
  · intro h
    have he : Real.exp (-Z*t^n)=1/2 := by linarith
    have hh := congrArg Real.log he
    rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num),Real.log_one] at hh
    linarith
  · intro h
    rw [show -Z*t^n=-(Real.log 2) by linarith [h], Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
#print axioms strict_growth
#print axioms log_linear
#print axioms half_equiv
end PhysicsBatch07.AvramiECTFEHalfTime
