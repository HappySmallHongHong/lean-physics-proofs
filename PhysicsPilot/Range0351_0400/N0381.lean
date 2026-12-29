import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Normalized Fredlund–Xing mathematical correction branch, not practical soil advice. -/
-- Primary source: https://doi.org/10.1016/j.sandf.2016.02.011
namespace PhysicsPilot.Range0351_0400.N0381
noncomputable section

def correction (s r M : ℝ) := 1-Real.log (1+s/r)/Real.log (1+M/r)
theorem endpoints (r M : ℝ) (hr : 0<r) (hM : 0<M) : correction 0 r M=1 ∧ correction M r M=0 := by
  have hh : 0<Real.log (1+M/r) := Real.log_pos (by have hp := div_pos hM hr; linarith)
  unfold correction
  simp [ne_of_gt hh]
theorem decreasing (r M : ℝ) (hr : 0<r) (hM : 0<M) : StrictAntiOn (fun s => correction s r M) (Set.Ici 0) := by
  intro s hs t ht hst
  have hs' : 0≤s := hs
  have hh : 0<Real.log (1+M/r) := Real.log_pos (by have hp := div_pos hM hr; linarith)
  unfold correction
  have h1 : 0<1+s/r := by positivity
  have h2 : 1+s/r<1+t/r := by linarith [div_lt_div_of_pos_right hst hr]
  have h3 := div_lt_div_of_pos_right (Real.strictMonoOn_log h1 (show 0<1+t/r by linarith) h2) hh
  linarith
theorem bounded (s r M : ℝ) (hr : 0<r) (hM : 0<M) (hs : 0≤s) (hsm : s≤M) : 0≤correction s r M ∧ correction s r M≤1 := by
  have hd := (decreasing r M hr hM).antitoneOn
  have h0 : (0:ℝ)∈Set.Ici 0 := by simp
  have h1 : M∈Set.Ici (0:ℝ) := hM.le
  refine ⟨?_,?_⟩
  · simpa [(endpoints r M hr hM).2] using hd hs h1 hsm
  · simpa [(endpoints r M hr hM).1] using hd h0 hs hs

end
#print axioms endpoints
#print axioms decreasing
#print axioms bounded
end PhysicsPilot.Range0351_0400.N0381
