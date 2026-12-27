import Mathlib.Tactic
namespace PhysicsPilot.Batch08.AbbeDispersionScale
-- https://www.mdpi.com/2073-4352/11/6/616 Eq2. Positive scaling of all index excesses.
theorem excess_scale (nD nF nC s : ℝ) (hs : s≠0) (hd : nF-nC≠0) :
    ((1+s*(nD-1))-1)/((1+s*(nF-1))-(1+s*(nC-1))) =
    (nD-1)/(nF-nC) := by
  have h : (1+s*(nF-1))-(1+s*(nC-1))=s*(nF-nC) := by ring
  rw [h]
  field_simp
  ring
#print axioms excess_scale
end PhysicsPilot.Batch08.AbbeDispersionScale
