import Mathlib.Tactic
namespace PhysicsPilot.Batch08.KelvinSilicaHysteresis
-- https://www.mdpi.com/1996-1944/15/17/6031 Eqs7,8.
-- Constant positive K=2γν/(RT); RH is fraction strictly between 0 and 1.
theorem critical_radius_unique (K RH r1 r2 : ℝ) (hK : 0<K)
    (h1 : r1≠0) (h2 : r2≠0)
    (ha : Real.log RH= -K/r1) (hb : Real.log RH= -K/r2) : r1=r2 := by
  have he : -K/r1 = -K/r2 := ha.symm.trans hb
  have h := (div_eq_div_iff h1 h2).mp he
  apply mul_left_cancel₀ (neg_ne_zero.mpr (ne_of_gt hK))
  linarith
theorem radius_positive (K RH : ℝ) (hK : 0<K) (hr : 0<RH) (hR : RH<1) :
    0 < -K/Real.log RH := div_pos_of_neg_of_neg (neg_neg_of_pos hK) (Real.log_neg hr hR)
#print axioms critical_radius_unique
#print axioms radius_positive
end PhysicsPilot.Batch08.KelvinSilicaHysteresis
