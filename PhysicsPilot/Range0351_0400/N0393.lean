import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

-- Primary source: https://arxiv.org/pdf/astro-ph/9911459#page=9
namespace PhysicsPilot.Range0351_0400.N0393
noncomputable section

-- Inverse-wavelength coordinate x, printed rounded coefficients.
def short (x R : ℝ) := 2.659*(-2.156+1.509*x-0.198*x^2+0.011*x^3)+R
def long (x R : ℝ) := 2.659*(-1.857+1.040*x)+R
theorem positive_short_derivative_factor (x : ℝ) : 0<1.509-0.396*x+0.033*x^2 := by
  nlinarith [sq_nonneg (x-6)]
theorem derivative_short (x R : ℝ) :
    HasDerivAt (fun t => short t R) (2.659*(1.509-0.396*x+0.033*x^2)) x := by
  have h := (((hasDerivAt_const x (-2.156:ℝ)).add ((hasDerivAt_id x).const_mul 1.509)).sub
    (((hasDerivAt_id x).pow 2).const_mul 0.198)).add (((hasDerivAt_id x).pow 3).const_mul 0.011)
  convert (h.const_mul 2.659).add_const R using 1
  simp [short,id_eq]
  norm_num
  ring
theorem short_increasing (R : ℝ) : StrictMono (fun x => short x R) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(derivative_short x R).deriv]
  exact mul_pos (by norm_num) (positive_short_derivative_factor x)
theorem long_increasing (x y R : ℝ) (h : x<y) : long x R<long y R := by
  unfold long
  linarith
theorem rounded_join_difference (R : ℝ) :
    short (1/0.63) R-long (1/0.63) R = -6269797027/250047000000 := by
  unfold short long
  ring

end
#print axioms positive_short_derivative_factor
#print axioms derivative_short
#print axioms short_increasing
#print axioms long_increasing
#print axioms rounded_join_difference
end PhysicsPilot.Range0351_0400.N0393
