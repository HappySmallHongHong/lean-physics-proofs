import Mathlib.Tactic
/-! AAPT PhysicsBowl 2024 Q18, p.5. Ideal acoustic tube, open-open fundamental432 Hz,
same length L>0 and speed v>0. Closed-open modes have odd harmonic number.
Ignore end corrections, ideal boundary conditions explicit.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=5 -/
namespace PhysicsPilot.Range0001_0050.N0047
def resonant (L v f:ℝ) : Prop := ∃ k:ℕ,4*L*f=(2*(k:ℝ)+1)*v
theorem modes (L v f:ℝ) (hL:0<L) (hopen:v=2*L*432) :
    resonant L v f ↔ ∃ k:ℕ,f=216*(2*(k:ℝ)+1) := by
  unfold resonant
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    rw [hopen] at hk
    apply (mul_left_cancel₀ (show L≠0 by positivity))
    nlinarith
  · rintro ⟨k,rfl⟩
    exact ⟨k,by rw [hopen]; ring⟩
theorem choices (L v:ℝ) (hL:0<L) (hopen:v=2*L*432) (f:ℝ)
    (hchoices:f=133∨f=288∨f=720∨f=1080∨f=1296) :
    resonant L v f ↔ f=1080 := by
  rw [modes L v f hL hopen]
  constructor
  · rintro ⟨k,hk⟩
    have hfbound:f≤1296 := by rcases hchoices with rfl|rfl|rfl|rfl|rfl <;> norm_num
    have hkbound : (k:ℝ)≤3 := by linarith
    have hkbound' : k≤3 := by exact_mod_cast hkbound
    interval_cases k <;> norm_num at hk <;> rw [hk] at hchoices ⊢ <;> norm_num at *
  · intro h
    subst f
    exact ⟨2,by norm_num⟩
#print axioms modes
#print axioms choices
end PhysicsPilot.Range0001_0050.N0047
