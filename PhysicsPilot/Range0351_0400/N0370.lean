import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Passive exponential circular surface-brightness profile and normalized radial primitive. -/
-- Primary source: https://articles.adsabs.harvard.edu/pdf/1970ApJ...160..811F#page=1
namespace PhysicsPilot.Range0351_0400.N0370
noncomputable section

def enclosed (x : ℝ) := 1-(1+x)*Real.exp (-x)
theorem endpoint : enclosed 0=0 := by simp [enclosed]
theorem primitive (x : ℝ) : HasDerivAt enclosed (x*Real.exp (-x)) x := by
  unfold enclosed
  have h1 := (hasDerivAt_id x).const_add (1:ℝ)
  have h2 := ((hasDerivAt_id x).neg).exp
  convert (h1.mul h2).const_sub (1:ℝ) using 1
  simp
  ring
theorem increase : StrictMonoOn enclosed (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact (fun x _ => (primitive x).continuousAt.continuousWithinAt)
  · intro x hx
    have hx' : 0<x := by simpa [interior_Ici] using hx
    rw [(primitive x).deriv]
    positivity
theorem below_one (x : ℝ) (hx : 0≤x) : enclosed x<1 := by
  unfold enclosed
  have h : 0<(1+x)*Real.exp (-x) := by positivity
  linarith

end
#print axioms endpoint
#print axioms primitive
#print axioms increase
#print axioms below_one
end PhysicsPilot.Range0351_0400.N0370
