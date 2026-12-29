import Mathlib.Tactic
/-! AAPT PhysicsBowl 2025 Q49, exam p.12, official explanation p.4:
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=12
https://aapt.org/Programs/PhysicsBowl/upload/PB25-Answers-solutions_v2.pdf#page=4
The answer E is correct, but the explanation erroneously says the fields
at the origin have opposite directions and cancel. Use the signed x-axis
Coulomb field of static point charges in vacuum; q>0, d>0, k>0.
SI: q coulombs, position metres, k N m²/C², electric field N/C,
potential volts. This is a correction to the explanation, not a change of
answer or a new research result. -/
namespace PhysicsPilot.Corrections.C0003
noncomputable def field (k charge x source : ℝ) : ℝ :=
    k*charge*(x-source)/|x-source|^3

noncomputable def potential (k charge x source : ℝ) : ℝ :=
    k*charge/|x-source|

theorem midpoint (k q d : ℝ) (hk : 0<k) (hq : 0<q) (hd : 0<d) :
    field k q 0 d = -(k*q/d^2) ∧
    field k (-q) 0 (-d) = -(k*q/d^2) ∧
    field k q 0 d + field k (-q) 0 (-d) = -(2*k*q/d^2) ∧
    field k q 0 d + field k (-q) 0 (-d) < 0 ∧
    potential k q 0 d + potential k (-q) 0 (-d) = 0 := by
  have hpos : 0<k*q/d^2 := by positivity
  have ep : field k q 0 d = -(k*q/d^2) := by
    unfold field
    rw [zero_sub,abs_neg,abs_of_pos hd]
    field_simp [ne_of_gt hd]
    ring
  have en : field k (-q) 0 (-d) = -(k*q/d^2) := by
    unfold field
    rw [sub_neg_eq_add,zero_add,abs_of_pos hd]
    field_simp [ne_of_gt hd]
    ring
  simp only [ep,en,true_and]
  refine ⟨?_,by linarith,?_⟩
  · ring
  · unfold potential
    rw [zero_sub,abs_neg,abs_of_pos hd,sub_neg_eq_add,zero_add,abs_of_pos hd]
    ring

#print axioms midpoint
end PhysicsPilot.Corrections.C0003
