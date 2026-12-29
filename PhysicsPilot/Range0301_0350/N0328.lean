import Mathlib

/- Source: https://www.aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2009_Exam.pdf#page=8
Classroom idealized compound machine; same input path and fixed incline rise ratio. -/
namespace PhysicsPilot.Range0301_0350.N0328
noncomputable section

def efficiency (weight force sine : ℝ) := weight*sine/force
theorem work_ratio (weight force sine dist : ℝ) (hf : 0<force) (hd : 0<dist) :
  (weight*(dist*sine))/(force*dist)=efficiency weight force sine := by
  unfold efficiency
  field_simp [ne_of_gt hf,ne_of_gt hd]
  ring
theorem source_efficiency : efficiency 100 75 (1/2)=2/3 ∧
  1-efficiency 100 75 (1/2)=1/3 := by norm_num [efficiency]

end
#print axioms work_ratio
#print axioms source_efficiency
end PhysicsPilot.Range0301_0350.N0328
