import Mathlib.Tactic
/-! AAPT 2015 Q35 p8. Equal M, positive force-time impulse J,
uniform disks r1<r2 at fixed frictionless central pivots. -/
namespace PhysicsPilot.Range0201_0250.N0210
theorem equal_energy (M r1 r2 J : ℝ) (hM : 0<M) (hr1:0<r1)
    (hr : r1<r2) (hJ:0<J) :
    r1*J<r2*J ∧ ((r1*J)^2/(M*r1^2)=J^2/M) ∧
    ((r2*J)^2/(M*r2^2)=J^2/M) := by
  have hr2 : 0<r2 := lt_trans hr1 hr
  refine ⟨mul_lt_mul_of_pos_right hr hJ,?_,?_⟩
  · field_simp; ring
  · field_simp; ring
#print axioms equal_energy
end PhysicsPilot.Range0201_0250.N0210
