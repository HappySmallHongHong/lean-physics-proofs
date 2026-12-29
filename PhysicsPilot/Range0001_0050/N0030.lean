import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ma, Fu, Xu, Liu (2017), Scientific Reports, doi:10.1038/s41598-017-01606-6,
Materials and Methods, SNR definition for camera comparison.
A conditional deduction from their photon/read-noise model, not a camera test. -/
namespace PhysicsPilot.Range0001_0050.N0030

noncomputable def snr (s qe excess rn : ℝ) : ℝ :=
  s*qe / Real.sqrt (s*qe + excess*s*qe + rn^2)

/-- On the model, ordinary camera e=0 and EMCCD e=1. Compare their
SNRs exactly without a square root in the comparison criterion. -/
theorem crossover (s qc qe rc re : ℝ)
    (hs : 0<s) (hc : 0<qc) (he : 0<qe) :
    snr s qe 1 re < snr s qc 0 rc ↔
      qe^2*rc^2-qc^2*re^2 < s*qc*qe*(2*qc-qe) := by
  have dc : 0 < s*qc+rc^2 := by positivity
  have de : 0 < 2*(s*qe)+re^2 := by positivity
  have hc' : 0 < Real.sqrt (s*qc+rc^2) := Real.sqrt_pos.2 dc
  have he' : 0 < Real.sqrt (2*(s*qe)+re^2) := Real.sqrt_pos.2 de
  have hsc : (Real.sqrt (s*qc+rc^2))^2=s*qc+rc^2 := Real.sq_sqrt dc.le
  have hse : (Real.sqrt (2*(s*qe)+re^2))^2=2*(s*qe)+re^2 := Real.sq_sqrt de.le
  unfold snr
  have rew₁ : s*qe+1*s*qe+re^2=2*(s*qe)+re^2 := by ring
  rw [rew₁]
  simp only [zero_mul, add_zero]
  rw [div_lt_div_iff₀ he' hc']
  have hx : 0 < s*qe*Real.sqrt (s*qc+rc^2) := by positivity
  have hy : 0 < s*qc*Real.sqrt (2*(s*qe)+re^2) := by positivity
  rw [← sq_lt_sq₀ hx.le hy.le]
  simp only [mul_pow, hsc, hse]
  have hs2 : 0<s^2 := by positivity
  constructor <;> intro h
  · have hh : s^2 * (qe^2*(s*qc+rc^2)) < s^2 * (qc^2*(2*(s*qe)+re^2)) := by
      simpa only [mul_assoc] using h
    have hhh := (mul_lt_mul_left hs2).mp hh
    nlinarith only [hhh]
  · have hh : qe^2*(s*qc+rc^2) < qc^2*(2*(s*qe)+re^2) := by nlinarith only [h]
    have hhh := (mul_lt_mul_left hs2).mpr hh
    simpa only [mul_assoc] using hhh

#print axioms crossover
end PhysicsPilot.Range0001_0050.N0030
