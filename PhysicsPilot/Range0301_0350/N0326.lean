import Mathlib

/- Source: https://www.aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2009_Exam.pdf#page=6
Classroom two-stage constant speed and uniformly slowing motion. -/
namespace PhysicsPilot.Range0301_0350.N0326
noncomputable section

def first (v t f : ℝ) := v*t*f
def second (v t f : ℝ) := v*t*(1-f)/2
theorem general_ratio (v t f : ℝ) (hv : 0<v) (ht : 0<t) (hf : f<1) :
  first v t f / second v t f = 2*f/(1-f) := by
  unfold first second
  field_simp [ne_of_gt hv,ne_of_gt ht,show 1-f ≠ 0 by linarith]
  ring
theorem source_ratio (v t : ℝ) (hv : 0<v) (ht : 0<t) :
  first v t (3/4) / second v t (3/4) = 6 := by
  rw [general_ratio v t (3/4) hv ht (by norm_num)]
  norm_num

end
#print axioms general_ratio
#print axioms source_ratio
end PhysicsPilot.Range0301_0350.N0326
