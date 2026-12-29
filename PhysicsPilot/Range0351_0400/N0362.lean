import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- CIE 117 unified glare index, abstract positive weighted source luminance-squared sum n and background b. -/
-- Primary source: https://files.cie.co.at/x046_2019/x046-PO150.pdf#page=2
namespace PhysicsPilot.Range0351_0400.N0362
noncomputable section

def score (n b : ℝ) := 8*Real.log (0.25*n/b)/Real.log 10
theorem uniform_scale (n b s : ℝ) (hn : 0<n) (hb : 0<b) (hs : 0<s) :
  score (s^2*n) (s*b)=score n b+8*Real.log s/Real.log 10 := by
  have h : 0.25*(s^2*n)/(s*b)=s*(0.25*n/b) := by
    field_simp [ne_of_gt hb,ne_of_gt hs]
    ring
  unfold score
  rw [h,Real.log_mul (ne_of_gt hs) (by positivity)]
  ring
theorem set_background_only (n b s : ℝ) (hn : 0<n) (hb : 0<b) (hs : 0<s) :
  score n (s*b)=score n b-8*Real.log s/Real.log 10 := by
  have h : 0.25*n/(s*b)=(0.25*n/b)/s := by
    field_simp [ne_of_gt hb,ne_of_gt hs]
    ring
  unfold score
  rw [h,Real.log_div (by positivity) (ne_of_gt hs)]
  ring

end
#print axioms uniform_scale
#print axioms set_background_only
end PhysicsPilot.Range0351_0400.N0362
