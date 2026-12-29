import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Room acoustics abstract early and late energies, no waveform reproduction or sound-exposure claim. -/
-- Primary source: https://github.com/Universite-Gustave-Eiffel/I-Simpa/blob/main/Docs/room_acoustics_parameters.rst
namespace PhysicsPilot.Range0351_0400.N0360
noncomputable section

def frac (a b : ℝ) := a/(a+b)
def clarity (a b : ℝ) := 10*Real.log (a/b)/Real.log 10
theorem odds (a b : ℝ) (ha : 0<a) (hb : 0<b) :
  frac a b/(1-frac a b)=a/b := by
  have hs : a+b≠0 := by positivity
  have h : 1-frac a b=b/(a+b) := by unfold frac; field_simp [hs]
  rw [h]
  unfold frac
  field_simp [hs,ne_of_gt hb]
theorem fraction_bounds (a b : ℝ) (ha : 0<a) (hb : 0<b) : 0<frac a b ∧ frac a b<1 := by
  unfold frac
  exact ⟨by positivity,(div_lt_one (by positivity)).2 (by linarith)⟩
theorem clarity_fraction (a b : ℝ) (ha : 0<a) (hb : 0<b) :
  frac a b=1/(1+Real.exp (-clarity a b*Real.log 10/10)) := by
  have h10 : Real.log (10:ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
  have he : -clarity a b*Real.log 10/10 = -Real.log (a/b) := by
    unfold clarity
    field_simp [h10]
    ring
  rw [he,Real.exp_neg,Real.exp_log (by positivity)]
  unfold frac
  field_simp [ne_of_gt ha,ne_of_gt hb,show a+b≠0 by positivity]

end
#print axioms odds
#print axioms fraction_bounds
#print axioms clarity_fraction
end PhysicsPilot.Range0351_0400.N0360
