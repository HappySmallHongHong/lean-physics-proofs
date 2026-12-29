import Mathlib.Tactic
/-! AAPT PhysicsBowl 2021 Q38 p.9, stationary person and boat separate horizontally;
isolated horizontal momentum and translational kinetic energy models.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=9
u denotes signed velocity of person, v of boat. -/
namespace PhysicsPilot.Range0101_0150.N0114
theorem energy (M m v u K : ℝ) (hm : m≠0)
    (momentum : M*v+m*u=0) (kinetic : K=(M*v^2+m*u^2)/2) :
    u=-(M*v/m) ∧ K=(M+M^2/m)*v^2/2 := by
  have hu : u=-(M*v/m) := by
    apply (eq_neg_iff_add_eq_zero).2
    field_simp
    linarith
  refine ⟨hu,?_⟩
  rw [kinetic,hu]
  field_simp; ring
theorem energy_positive (M m v : ℝ) (hM : 0<M) (hm : 0<m) (hv : v≠0) :
    0<(M+M^2/m)*v^2/2 := by positivity
#print axioms energy
#print axioms energy_positive
end PhysicsPilot.Range0101_0150.N0114
