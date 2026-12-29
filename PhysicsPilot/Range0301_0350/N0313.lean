import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://pmc.ncbi.nlm.nih.gov/articles/PMC7455947/
Yang et al. 2020 Food Science & Nutrition p4268 Eq4. Sisko apparent viscosity offset + power; positive rate, positive consistency, shear-thinning exponent below 1. -/
namespace PhysicsPilot.Range0301_0350.N0313
noncomputable def viscosity (eta k n g : ℝ) := eta+k*g^(n-1)
theorem floor_strict (eta k n g : ℝ) (hk:0<k) (hg:0<g) : eta<viscosity eta k n g := by
  unfold viscosity
  have h:0<k*g^(n-1):=by positivity
  linarith
theorem decreasing (eta k n x y : ℝ) (hk:0<k) (hn:n<1) (hx:0<x) (hxy:x<y) :
    viscosity eta k n y<viscosity eta k n x := by
  unfold viscosity
  have h: y^(n-1)<x^(n-1):=Real.rpow_lt_rpow_of_neg hx hxy (by linarith)
  linarith [mul_lt_mul_of_pos_left h hk]
theorem doubled_excess (eta k n g : ℝ) (hg:0<g) :
    viscosity eta k n (2*g)-eta=2^(n-1)*(viscosity eta k n g-eta) := by
  unfold viscosity
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hg.le]
  ring
#print axioms floor_strict
#print axioms decreasing
#print axioms doubled_excess
end PhysicsPilot.Range0301_0350.N0313
