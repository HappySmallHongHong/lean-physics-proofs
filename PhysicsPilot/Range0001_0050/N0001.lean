import Mathlib.Tactic

/-! AAPT PhysicsBowl 2025 Q27, p.7.
The positive tangential gravitational acceleration is g, and kinetic friction per mass is f.
The two trips cover identical positive distance s, starting or ending at rest.
The standard constant-acceleration displacement equations and Newton's law are explicit assumptions.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=7 -/
namespace PhysicsPilot.Range0001_0050.N0001

theorem comparison (g f aup adown tup tdown s : ℝ)
    (hf : 0 < f) (hdown : 0 < adown) (htu : 0 < tup) (htd : 0 < tdown)
    (ha : aup = g + f) (hb : adown = g - f)
    (hu : 2*s = aup*tup^2) (hd : 2*s = adown*tdown^2) :
    tup < tdown ∧ aup > adown := by
  have hc : adown < aup := by linarith
  refine ⟨?_,hc⟩
  by_contra! hn
  have ht : tdown^2 ≤ tup^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ tup + tdown by positivity)]
  have ht1 : adown*tdown^2 ≤ adown*tup^2 := mul_le_mul_of_nonneg_left ht hdown.le
  have ht2 : adown*tup^2 < aup*tup^2 := mul_lt_mul_of_pos_right hc (by positivity)
  linarith

#print axioms comparison
end PhysicsPilot.Range0001_0050.N0001
