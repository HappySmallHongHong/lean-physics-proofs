import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Cox and Munk 1954 §6.3 directional regression and separately fitted total, passive sea-surface statistics. -/
-- Primary source: https://userpages.umbc.edu/~martins/PHYS650/Cox%20and%20Munk%20Glint%20paper.pdf#page=10
namespace PhysicsPilot.Range0351_0400.N0364
noncomputable section

def cross (w : ℝ) := 0.003+0.00192*w
def up (w : ℝ) := 0.00316*w
def totalFit (w : ℝ) := 0.003+0.00512*w
theorem fit_difference (w : ℝ) : totalFit w-(cross w+up w)=0.00004*w := by unfold totalFit cross up; ring
theorem anisotropy_threshold (w : ℝ) : cross w=up w ↔ w=75/31 := by
  unfold cross up
  constructor <;> intro h <;> linarith
theorem directional_ratio_increasing (x y : ℝ) (hx : 0≤x) (hxy : x<y) :
  up x/cross x<up y/cross y := by
  have hy : 0≤y := le_trans hx (le_of_lt hxy)
  unfold up cross
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

end
#print axioms fit_difference
#print axioms anisotropy_threshold
#print axioms directional_ratio_increasing
end PhysicsPilot.Range0351_0400.N0364
