import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://iapws.org/public/documents/6dGkr/Supp-sat.pdf#page=4
namespace PhysicsPilot.Range0351_0400.N0400
noncomputable section

-- x is the sixth root of the normalized reduced temperature distance.
def F (x : ℝ) := -2.03150240*x^2-2.68302940*x^4-5.38626492*x^8-
  17.2991605*x^18-44.7586581*x^37-63.9201063*x^71
def rho (x : ℝ) := Real.exp (F x)
theorem strictly_decreasing (x y : ℝ) (hx : 0≤x) (hxy : x<y) : F y<F x := by
  have h2 : x^2<y^2 := pow_lt_pow_left₀ hxy hx (by norm_num)
  have h4 : x^4≤y^4 := pow_le_pow_left₀ hx hxy.le 4
  have h8 : x^8≤y^8 := pow_le_pow_left₀ hx hxy.le 8
  have h18 : x^18≤y^18 := pow_le_pow_left₀ hx hxy.le 18
  have h37 : x^37≤y^37 := pow_le_pow_left₀ hx hxy.le 37
  have h71 : x^71≤y^71 := pow_le_pow_left₀ hx hxy.le 71
  unfold F
  linarith
theorem origin : rho 0=1 := by norm_num [rho,F]
theorem density_range (x : ℝ) (hx : 0<x) : 0<rho x ∧ rho x<1 := by
  unfold rho
  refine ⟨Real.exp_pos _,?_⟩
  apply Real.exp_lt_one_iff.mpr
  have hh := strictly_decreasing 0 x le_rfl hx
  norm_num [F] at hh ⊢
  exact hh

end
#print axioms strictly_decreasing
#print axioms origin
#print axioms density_range
end PhysicsPilot.Range0351_0400.N0400
