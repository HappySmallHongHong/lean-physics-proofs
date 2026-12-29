import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Hu et al 2012 passive ocean-color three-band linear-baseline difference, wavelengths fixed. -/
-- Primary source: https://agupubs.onlinelibrary.wiley.com/doi/full/10.1029/2011JC007395
namespace PhysicsPilot.Range0351_0400.N0358
noncomputable section

def ci (b g r lb lg lr : ℝ) := g-(b+(lg-lb)/(lr-lb)*(r-b))
theorem affine_nuisance (b g r lb lg lr a c : ℝ) (h : lr≠lb) :
 ci (b+a+c*lb) (g+a+c*lg) (r+a+c*lr) lb lg lr=ci b g r lb lg lr := by
  unfold ci
  field_simp [sub_ne_zero.mpr h]
  ring
theorem linear_baseline (lb lg lr a c : ℝ) (h : lr≠lb) :
  ci (a+c*lb) (a+c*lg) (a+c*lr) lb lg lr=0 := by
  unfold ci
  field_simp [sub_ne_zero.mpr h]
  ring
theorem exact_seawifs (b g r : ℝ) : ci b g r 443 555 670=g-(115*b+112*r)/227 := by
  unfold ci
  ring
theorem half_weight_difference (b g r : ℝ) : ci b g r 443 555 670-(g-(b+r)/2)=3*(r-b)/454 := by
  unfold ci
  ring

end
#print axioms affine_nuisance
#print axioms linear_baseline
#print axioms exact_seawifs
#print axioms half_weight_difference
end PhysicsPilot.Range0351_0400.N0358
