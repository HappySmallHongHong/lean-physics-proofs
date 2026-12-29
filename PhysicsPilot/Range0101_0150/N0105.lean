import Mathlib.Tactic
/-! AAPT PhysicsBowl 2021 Q7 p.3: comparison of mechanical powers of two ideal cranes.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=3
Only useful output work and elapsed time, not actual crane efficiency. -/
namespace PhysicsPilot.Range0101_0150.N0105
theorem equal_work_ratio (w t1 t2 p1 p2 : ℝ) (hw : 0<w) (_ht1 : 0<t1) (ht2 : 0<t2)
    (h1 : p1=w/t1) (h2 : p2=w/t2) :
    p2/p1=t1/t2 := by
  rw [h1,h2]
  field_simp; ring
theorem exam (p1 p2 : ℝ)
    (h1 : p1=8000*40/(20*60)) (h2 : p2=6400*50/(16*60)) :
    p1=800/3 ∧ p2=1000/3 ∧ p2/p1=5/4 ∧ p1<p2 := by
  rw [h1,h2]
  norm_num
#print axioms equal_work_ratio
#print axioms exam
end PhysicsPilot.Range0101_0150.N0105
