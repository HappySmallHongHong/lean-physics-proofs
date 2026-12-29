import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Cardelli infrared branch, conditional normalized extinction on its stated source domain. -/
-- Primary source: https://articles.adsabs.harvard.edu/pdf/1989ApJ...345..245C#page=5
namespace PhysicsPilot.Range0351_0400.N0369
noncomputable section

def branch (x R : ℝ) := x^(1.61:ℝ)*(0.574-0.527/R)
theorem positive_iff (x R : ℝ) (hx : 0<x) (hR : 0<R) : 0<branch x R ↔ 527/574<R := by
  unfold branch
  have hp := Real.rpow_pos_of_pos hx (1.61:ℝ)
  rw [mul_pos_iff_of_pos_left hp]
  constructor <;> intro h
  · have hh := (div_lt_iff₀ hR).mp (show (0.527:ℝ)/R<0.574 by linarith)
    linarith
  · have hh := (div_lt_iff₀ hR).mpr (show (0.527:ℝ)<0.574*R by linarith)
    linarith
theorem increasing_R (x R S : ℝ) (hx : 0<x) (hR : 0<R) (hRS : R<S) : branch x R<branch x S := by
  unfold branch
  apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos hx _)
  have hh := (div_lt_div_iff₀ (show 0<S by linarith) hR).mpr (show (0.527:ℝ)*R<0.527*S by linarith)
  linarith
theorem inverse_R (x R : ℝ) (hx : 0<x) (_hR : 0<R) :
    (0.527:ℝ)/(0.574-branch x R/x^(1.61:ℝ))=R := by
  unfold branch
  have hp : x^(1.61:ℝ)≠0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
  rw [mul_div_cancel_left₀ _ hp]
  have hh : (0.574:ℝ)-(0.574-0.527/R)=0.527/R := by ring
  rw [hh]
  field_simp [ne_of_gt _hR]

end
#print axioms positive_iff
#print axioms increasing_R
#print axioms inverse_R
end PhysicsPilot.Range0351_0400.N0369
