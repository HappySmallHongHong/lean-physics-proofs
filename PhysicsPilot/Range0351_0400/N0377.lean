import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Affine band averages in the two narrow D4000 passbands; average model explicit. -/
-- Primary source: https://arxiv.org/pdf/astro-ph/9906470#page=6
namespace PhysicsPilot.Range0351_0400.N0377
noncomputable section

def meanAffine (a b low high : ℝ) := a+b*(low+high)/2
def breakRatio (a b : ℝ) := meanAffine a b 4000 4100/meanAffine a b 3850 3950
theorem centers (a b : ℝ) : meanAffine a b 4000 4100=a+4050*b ∧ meanAffine a b 3850 3950=a+3900*b := by
  unfold meanAffine
  constructor <;> ring
theorem difference (a b : ℝ) : meanAffine a b 4000 4100-meanAffine a b 3850 3950=150*b := by
  rw [(centers a b).1,(centers a b).2];ring
theorem above_one (a b : ℝ) (h : 0<a+3900*b) : 1<breakRatio a b ↔ 0<b := by
  unfold breakRatio
  rw [(centers a b).1,(centers a b).2,lt_div_iff₀ h]
  constructor <;> intro hh <;> linarith
theorem scale (a b k : ℝ) (hk : 0<k) (h : 0<a+3900*b) : breakRatio (k*a) (k*b)=breakRatio a b := by
  unfold breakRatio
  rw [(centers _ _).1,(centers _ _).2,(centers a b).1,(centers a b).2]
  have he : k*a+3900*(k*b)=k*(a+3900*b) := by ring
  rw [he]
  field_simp [ne_of_gt hk,ne_of_gt h]
  ring

end
#print axioms centers
#print axioms difference
#print axioms above_one
#print axioms scale
end PhysicsPilot.Range0351_0400.N0377
