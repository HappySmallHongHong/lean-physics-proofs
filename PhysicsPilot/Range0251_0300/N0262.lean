import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.mdpi.com/2072-4292/9/7/675
Remote Sensing 9(7)675 Eq4 aerosol Henyey–Greenstein phase function, normalized positive prefactor A and asymmetry 0<g<1. Passive atmospheric observation model. -/
namespace PhysicsPilot.Range0251_0300.N0262
noncomputable def phase (A g c : ℝ) := A/(1-2*g*c+g^2)^(3/2:ℝ)
theorem positive_base (g c : ℝ) (hg:0<g) (hg1:g<1) (hc:c≤1) :
    0<1-2*g*c+g^2 := by
  have hs : 0<(1-g)^2 := sq_pos_of_pos (sub_pos.mpr hg1)
  nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hc)]
theorem forward_monotone (A g c d : ℝ) (hA:0<A) (hg:0<g) (hg1:g<1) (hcd:c<d) (hd:d≤1) :
    phase A g c<phase A g d := by
  have hc : c≤1 := le_trans hcd.le hd
  have hp := positive_base g c hg hg1 hc
  have hq := positive_base g d hg hg1 hd
  have hb : 1-2*g*d+g^2 < 1-2*g*c+g^2 := by
    nlinarith [mul_pos hg (sub_pos.mpr hcd)]
  unfold phase
  exact div_lt_div_of_pos_left hA (Real.rpow_pos_of_pos hq _) (Real.rpow_lt_rpow hq.le hb (by norm_num))
theorem endpoint_ratio (A g : ℝ) (hA:0<A) (hg:0<g) (hg1:g<1) :
    phase A g 1 / phase A g (-1) = ((1+g)/(1-g))^3 := by
  unfold phase
  rw [show 1-2*g*1+g^2=(1-g)^2 by ring,show 1-2*g*(-1)+g^2=(1+g)^2 by ring]
  have hm : 0<1-g := sub_pos.mpr hg1
  have hp : 0<1+g := by linarith
  rw [← Real.rpow_natCast (1-g) 2,← Real.rpow_mul hm.le,← Real.rpow_natCast (1+g) 2,← Real.rpow_mul hp.le]
  rw [show (↑(2:ℕ):ℝ)*(3/2)=↑(3:ℕ) by norm_num]
  simp only [Real.rpow_natCast]
  field_simp [hA.ne',hm.ne',hp.ne']
  ring
#print axioms positive_base
#print axioms forward_monotone
#print axioms endpoint_ratio
end PhysicsPilot.Range0251_0300.N0262
