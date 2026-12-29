import Mathlib.Tactic
/-! AAPT PhysicsBowl 2021 Q35 p.8, ideal motorcycle wheel rotation energy as fraction
of full moving mass translational energy, two uniform wheels each mass m.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=8
Roll without slipping; radius r≠0 and nonzero common translational speed v. -/
namespace PhysicsPilot.Range0101_0150.N0112
theorem ratio (M m r v : ℝ) (hM:M≠0) (hr:r≠0) (hv:v≠0) :
    (2*((m*r^2/2)*(v/r)^2/2))/(M*v^2/2)=m/M := by
  field_simp; ring
theorem exam (r v : ℝ) (hr:r≠0) (hv:v≠0) :
    (2*((10*r^2/2)*(v/r)^2/2))/(150*v^2/2)=1/15 := by
  rw [ratio 150 10 r v (by norm_num) hr hv]
  norm_num
#print axioms ratio
#print axioms exam
end PhysicsPilot.Range0101_0150.N0112
