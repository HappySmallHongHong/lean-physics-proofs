import Mathlib

/- Source: https://www.aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2009_Exam.pdf#page=6
Abstract discrete energy levels; only two strictly downward transitions. -/
namespace PhysicsPilot.Range0301_0350.N0325
noncomputable section

def level (e : ℤ) : Prop := e = -1 ∨ e = -3 ∨ e = -7 ∨ e = -12
def pair (a b : ℤ) : Prop :=
  ∃ mid : ℤ, level mid ∧ -12 < mid ∧ mid < -1 ∧ a = -1-mid ∧ b = mid+12
theorem possible_pairs (a b : ℤ) : pair a b ↔ (a=2 ∧ b=9) ∨ (a=6 ∧ b=5) := by
  constructor
  · rintro ⟨m,hm,hlo,hhi,ha,hb⟩
    rcases hm with h|h|h|h <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨-3,Or.inr (Or.inl rfl),by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨-7,Or.inr (Or.inr (Or.inl rfl)),by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem impossible_four (a b : ℤ) (h : pair a b) : a ≠ 4 ∧ b ≠ 4 := by
  rcases (possible_pairs a b).mp h with h|h <;> omega

end
#print axioms possible_pairs
#print axioms impossible_four
end PhysicsPilot.Range0301_0350.N0325
