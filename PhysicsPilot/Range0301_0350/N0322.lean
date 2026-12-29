import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.mdpi.com/2072-4292/12/19/3211
Passive planetary photometry Lommel–Seeliger scattering factor, positive incident and emergence cosines; normalized by common scale. Does not model actual scene or sensor operations. -/
namespace PhysicsPilot.Range0301_0350.N0322
noncomputable def factor (ci ce : ℝ) := ci/(ci+ce)
theorem complementary (ci ce : ℝ) (hi:0<ci) (he:0<ce) : factor ci ce+factor ce ci=1 := by
  unfold factor
  field_simp [show ci+ce≠0 by positivity,show ce+ci≠0 by positivity]
  ring
theorem strict_bounds (ci ce : ℝ) (hi:0<ci) (he:0<ce) : 0<factor ci ce ∧ factor ci ce<1 := by
  unfold factor
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    linarith
theorem same_cosine (ci : ℝ) (hi:0<ci) : factor ci ci=1/2 := by
  unfold factor
  field_simp [show ci+ci≠0 by positivity]
  ring
#print axioms complementary
#print axioms strict_bounds
#print axioms same_cosine
end PhysicsPilot.Range0301_0350.N0322
