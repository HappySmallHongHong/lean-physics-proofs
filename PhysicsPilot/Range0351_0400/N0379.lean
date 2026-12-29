import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Two CIE contrast definitions under positive unequal passive luminances. -/
-- Primary source: https://cie.co.at/eilvterm/17-22-091
namespace PhysicsPilot.Range0351_0400.N0379
noncomputable section

def C1 (L H : ℝ) := (L-H)/L
def C2 (L H : ℝ) := (L-H)/(L+H)
theorem transforms (L H : ℝ) (hH : 0<H) (hLH : H<L) :
    C2 L H=C1 L H/(2-C1 L H) ∧ C1 L H=2*C2 L H/(1+C2 L H) := by
  have hL : 0<L := by linarith
  unfold C1 C2
  have hsum : L+H≠0 := by linarith
  constructor
  · have h : 2-(L-H)/L=(L+H)/L := by field_simp [ne_of_gt hL]; ring
    rw [h]; field_simp [ne_of_gt hL,hsum]
  · field_simp [ne_of_gt hL,hsum]; ring
theorem bounds (L H : ℝ) (hH : 0<H) (hLH : H<L) : 0<C2 L H ∧ C2 L H<C1 L H ∧ C1 L H<1 := by
  have hL : 0<L := by linarith
  unfold C1 C2
  exact ⟨div_pos (sub_pos.mpr hLH) (by positivity),div_lt_div_of_pos_left (sub_pos.mpr hLH) hL (by linarith), (div_lt_iff₀ hL).mpr (by linarith)⟩
theorem scale (L H k : ℝ) (hk : 0<k) (hH : 0<H) (hLH : H<L) :
    C1 (k*L) (k*H)=C1 L H ∧ C2 (k*L) (k*H)=C2 L H := by
  have hL : 0<L := by linarith
  unfold C1 C2
  constructor <;> field_simp [ne_of_gt hk,ne_of_gt hL,show L+H≠0 by linarith] <;> ring

end
#print axioms transforms
#print axioms bounds
#print axioms scale
end PhysicsPilot.Range0351_0400.N0379
