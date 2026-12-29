import Mathlib

/- Source: https://www.aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2009_Exam.pdf#page=9
Two coaxial passive uniform disks, second initially stationary. Conditional conservation of angular momentum. -/
namespace PhysicsPilot.Range0301_0350.N0330
noncomputable section

theorem final_speed (i w u : ℝ) (hi : 0 < i) (h : i*w=(i+i/2)*u) : u=2*w/3 := by
  have hh : i*(u-2*w/3)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt hi))
theorem energy_fraction (i w u : ℝ) (hi : 0 < i) (hw : w≠0)
  (h : i*w=(i+i/2)*u) :
  ((i+i/2)*u^2/2)/(i*w^2/2)=2/3 := by
  rw [final_speed i w u hi h]
  field_simp [ne_of_gt hi,hw]
  ring
theorem inertia_ratio (m r : ℝ) : ((2*m)*(r/2)^2/2)=(m*r^2/2)/2 := by ring

end
#print axioms final_speed
#print axioms energy_fraction
#print axioms inertia_ratio
end PhysicsPilot.Range0301_0350.N0330
