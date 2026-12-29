import Mathlib.Tactic
/-! AAPT PhysicsBowl 2021 Q21 p.6. Two equally charged ideal balloons, centers 30 cm apart.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=6
Tared mass indication 0.32 g; point/spherically symmetric charge model, g=10, Coulomb factor 9e9.
q is the magnitude in nC, not polarity. -/
namespace PhysicsPilot.Range0101_0150.N0107
theorem magnitude_sq (m g r k q : ℝ) (hk : k≠0) (hr : r≠0)
    (balance : k*q^2/r^2=m*g) : q^2=m*g*r^2/k := by
  field_simp [hr] at balance
  apply (eq_div_iff hk).2
  nlinarith
theorem exam (q : ℝ) (hq : 0≤q)
    (h : (9000000000:ℝ)*(q/1000000000)^2/(3/10)^2=(32/100000)*10) :
    178<q ∧ q<180 := by
  norm_num at h
  constructor
  · by_contra! hn
    nlinarith [sq_nonneg q, mul_nonneg hq (sub_nonneg.mpr hn)]
  · by_contra! hn
    nlinarith [sq_nonneg (q-180)]
#print axioms magnitude_sq
#print axioms exam
end PhysicsPilot.Range0101_0150.N0107
