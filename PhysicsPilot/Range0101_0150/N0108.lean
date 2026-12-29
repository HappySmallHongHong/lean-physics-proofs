import Mathlib.Tactic
/-! AAPT PhysicsBowl 2021 Q29 p.7. Rotor accelerometer plateau 27.7 m/s²,
orthogonal radial specific-force and constant vertical proper acceleration g=10. Positive radial magnitude.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=7
Ideal measurement decomposition, not advice on operating rides. -/
namespace PhysicsPilot.Range0101_0150.N0108
theorem radial_unique (g z a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (h1 : a^2+g^2=z^2) (h2 : b^2+g^2=z^2) : a=b := by
  nlinarith [sq_nonneg (a-b)]
theorem exam (a : ℝ) (ha : 0≤a) (h : a^2+10^2=(277/10)^2) :
    a^2=66729/100 ∧ 258/10<a ∧ a<259/10 := by
  have hs : a^2=66729/100 := by nlinarith
  refine ⟨hs,?_,?_⟩
  · by_contra! hn
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hn)]
  · by_contra! hn
    nlinarith [sq_nonneg (a-259/10)]
#print axioms radial_unique
#print axioms exam
end PhysicsPilot.Range0101_0150.N0108
