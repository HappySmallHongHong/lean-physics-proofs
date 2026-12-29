import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Continuity of nominal Kroupa piecewise stellar-mass exponents under stated common scaling convention. -/
-- Primary source: https://arxiv.org/pdf/astro-ph/0009005#page=8
namespace PhysicsPilot.Range0351_0400.N0383
noncomputable section

def power (c a m : ℝ) := c*m^(-a)
theorem continuity_factor (m c a : ℝ) (hm : 0<m) : power c a m=power (m*c) (a+1) m := by
  unfold power
  rw [show -(a+1)=(-a)+(-1) by ring,Real.rpow_add hm,Real.rpow_neg_one]
  field_simp [ne_of_gt hm]
  ring
theorem source_breaks (c : ℝ) :
    power c 0.3 0.08=power (0.08*c) 1.3 0.08 ∧
    power (0.08*c) 1.3 0.5=power (0.5*(0.08*c)) 2.3 0.5 := by
  constructor
  · convert continuity_factor 0.08 c 0.3 (by norm_num) using 1; norm_num
  · convert continuity_factor 0.5 (0.08*c) 1.3 (by norm_num) using 1; norm_num
theorem log_mass_shape (m c a : ℝ) (hm : 0<m) : m*power c a m=c*m^(1-a) := by
  unfold power
  rw [show 1-a=(-a)+1 by ring,Real.rpow_add hm,Real.rpow_one]
  ring
theorem low_rises (m M c : ℝ) (hm : 0<m) (hM : m<M) (hc : 0<c) : m*power c 0.3 m<M*power c 0.3 M := by
  rw [log_mass_shape m c _ hm,log_mass_shape M c _ (by linarith)]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hm.le hM (by norm_num)) hc
theorem high_falls (m M c a : ℝ) (hm : 0<m) (hM : m<M) (hc : 0<c) (ha : 1<a) : M*power c a M<m*power c a m := by
  rw [log_mass_shape m c _ hm,log_mass_shape M c _ (by linarith)]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_neg hm hM (by linarith)) hc

end
#print axioms continuity_factor
#print axioms source_breaks
#print axioms log_mass_shape
#print axioms low_rises
#print axioms high_falls
end PhysicsPilot.Range0351_0400.N0383
