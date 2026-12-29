import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Bodhaine 1999 Eq2 passive Rayleigh atmospheric depolarization factor. -/
-- Primary source: https://web.gps.caltech.edu/~vijay/Papers/Rayleigh_Scattering/Bodhaine-etal-99.pdf#page=1
namespace PhysicsPilot.Range0351_0400.N0356
noncomputable section

def factor (r : ℝ) := (6+3*r)/(6-7*r)
theorem at_zero : factor 0=1 := by norm_num [factor]
theorem increasing (x y : ℝ) (_hx : 0≤x) (hxy : x<y) (hy : y<6/7) : factor x<factor y := by
  unfold factor
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
  nlinarith
theorem inverse (r : ℝ) (hr : 0≤r) (hr1 : r<6/7) :
  6*(factor r-1)/(7*factor r+3)=r := by
  have hh : 0<factor r := by unfold factor; apply div_pos <;> linarith
  have hn : 7*factor r+3≠0 := by linarith
  apply (div_eq_iff hn).2
  unfold factor
  field_simp [show 6-7*r ≠ 0 by linarith]
  ring

end
#print axioms at_zero
#print axioms increasing
#print axioms inverse
end PhysicsPilot.Range0351_0400.N0356
