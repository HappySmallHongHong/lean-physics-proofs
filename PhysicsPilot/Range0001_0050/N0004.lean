import Mathlib.Tactic

/-! AAPT PhysicsBowl 2025 Q36 p.9. Disk pulled tangentially by a rope on a frictionless table.
Under the fixed lever arm model, linear impulse J gives mv=J and angular impulse RJ gives Iω=RJ.
From rest, these are the impulse laws even when tension varies in magnitude.
We derive the ratio of translational kinetic energy to total kinetic energy.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=9 -/
namespace PhysicsPilot.Range0001_0050.N0004

theorem ratio (M I R J v ω : ℝ) (hM : 0 < M) (hI : 0 < I)
    (hJ : 0 < J) (hv : M*v = J) (hw : I*ω = R*J) :
    ((1/2:ℝ)*M*v^2)/((1/2:ℝ)*M*v^2+(1/2:ℝ)*I*ω^2) =
      I/(I+M*R^2) := by
  have hvp : 0 < v := by
    by_contra! h
    have hneg := mul_nonpos_of_nonneg_of_nonpos hM.le h
    linarith
  have hp : 0 < (1/2:ℝ)*M*v^2+(1/2:ℝ)*I*ω^2 := by positivity
  have hq : 0 < I+M*R^2 := by positivity
  have hv' : v = J/M := (eq_div_iff (ne_of_gt hM)).2 (by linarith [mul_comm v M])
  have hw' : ω = R*J/I := (eq_div_iff (ne_of_gt hI)).2 (by linarith [mul_comm ω I])
  apply (div_eq_div_iff (ne_of_gt hp) (ne_of_gt hq)).2
  rw [hv',hw']
  field_simp; ring

#print axioms ratio
end PhysicsPilot.Range0001_0050.N0004
