import Mathlib.Tactic
/-! AAPT 2025 PhysicsBowl Q20, p.6.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=6
Textbook circular motion on an ideal level road, steady speed. SI m kg,
r m, v m/s, g m/s², force N. Available static friction is bounded by
μmg with no other horizontal force, and Newton's law requires mv²/r.
The static model predicts loss of adhesion when this required force exceeds
the bound. It is not a real cycling safety recommendation. -/
namespace PhysicsPilot.Range0001_0050.N0007
def feasible (m r g mu v : ℝ) : Prop := ∃ force : ℝ,
    0≤force ∧ force=m*v^2/r ∧ force≤mu*m*g

theorem criterion (m r g mu v : ℝ) (hm : 0<m) (hr : 0<r) :
    feasible m r g mu v ↔ v^2≤mu*g*r := by
  unfold feasible
  constructor
  · rintro ⟨f,_,rfl,h⟩
    have h' := (div_le_iff₀ hr).mp h
    apply (mul_le_mul_left hm).mp
    nlinarith only [h']
  · intro h
    refine ⟨m*v^2/r,div_nonneg (mul_nonneg hm.le (sq_nonneg v)) hr.le,rfl,?_⟩
    apply (div_le_iff₀ hr).mpr
    have h' := mul_le_mul_of_nonneg_left h hm.le
    nlinarith only [h']

theorem solution (v : ℝ) (hv : 0≤v) :
    feasible 70 20 10 (1/2) v ↔ v≤10 := by
  rw [criterion _ _ _ _ _ (by norm_num) (by norm_num)]
  norm_num
  constructor
  · intro h; by_contra! H; nlinarith
  · intro h; nlinarith

theorem given_speed : ¬feasible 70 20 10 (1/2) 11 ∧
    (70:ℝ)*11^2/20 = 847/2 ∧ (1/2:ℝ)*70*10=350 := by
  rw [solution 11 (by norm_num)]
  norm_num

#print axioms criterion
#print axioms solution
#print axioms given_speed
end PhysicsPilot.Range0001_0050.N0007
