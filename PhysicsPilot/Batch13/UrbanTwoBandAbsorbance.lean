import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Atmosphere 16 (2025) 599 Eqs1,6–9, common background subtraction in scalar Beer–Lambert model. Ambient pollution model only; positive intensities and path length. No device design. -/
namespace PhysicsBatch13.UrbanTwoBandAbsorbance

theorem log_ratio_concentration (I10 I20 N sigma1 sigma2 L bg : ℝ)
    (h1:0<I10) (h2:0<I20) (hL:0<L) (hs:sigma1≠sigma2) :
    (Real.log (I10/I20) -
       Real.log ((I10*Real.exp (-(N*sigma1+bg)*L))/(I20*Real.exp (-(N*sigma2+bg)*L)))) /
       (L*(sigma1-sigma2)) = N := by
  have hn : L*(sigma1-sigma2) ≠ 0 := mul_ne_zero (ne_of_gt hL) (sub_ne_zero.mpr hs)
  rw [Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
  rw [Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul (ne_of_gt h1) (by positivity),Real.log_mul (ne_of_gt h2) (by positivity)]
  rw [Real.log_exp,Real.log_exp]
  apply (div_eq_iff hn).mpr
  ring
#print axioms log_ratio_concentration

end PhysicsBatch13.UrbanTwoBandAbsorbance
