import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Ideal low-voltage classroom inductor circuit, initial parallel branch currents and current continuity. -/
-- Primary source: https://aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2008_Exam.pdf#page=9
namespace PhysicsPilot.Range0301_0350.N0350
noncomputable section

def jump (e r1 r2 : ℝ) := r1*(e/r1+e/r2)-e
theorem simplification (e r1 r2 : ℝ) (h1 : r1≠0) : jump e r1 r2=e*r1/r2 := by
  unfold jump
  by_cases h2 : r2=0
  · rw [h2]
    field_simp [h1]
  · field_simp [h1,h2]
    ring
theorem source_voltage : jump 12 4 8=6 := by norm_num [jump]
theorem positive_lift (e r1 r2 : ℝ) (he : 0<e) (h1 : 0<r1) (h2 : 0<r2) :
  0<jump e r1 r2 := by rw [simplification e r1 r2 (ne_of_gt h1)]; positivity

end
#print axioms simplification
#print axioms source_voltage
#print axioms positive_lift
end PhysicsPilot.Range0301_0350.N0350
