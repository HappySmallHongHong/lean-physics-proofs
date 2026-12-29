import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- AAPT 2014 Q50, special-relativity clock thought experiment. β=.8; 90 s earth reception; assume flat spacetime ideal inertial clocks, not operational guidance. -/
namespace PhysicsPilot.Range0201_0250.N0240

theorem observed_not_simultaneous (em obs sim : ℝ)
    (hrec : em+0.8*em=90) (hobs : obs=0.6*em)
    (hsim : sim=0.6*90) :
    em=50 ∧ obs=30 ∧ sim=54 ∧ obs<sim := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
theorem retarded_rate_identity (b s : ℝ) (hb : 0 ≤ b) (_hb1 : b < 1)
    (_hs : 0 < s) (hss : s^2=1-b^2) :
    (s/(1+b))^2=(1-b)/(1+b) := by
  have hn : 1+b ≠ 0 := by positivity
  field_simp [hn]
  nlinarith
#print axioms observed_not_simultaneous
#print axioms retarded_rate_identity

end PhysicsPilot.Range0201_0250.N0240
