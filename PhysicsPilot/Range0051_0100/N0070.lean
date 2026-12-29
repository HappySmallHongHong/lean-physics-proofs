import Mathlib.Tactic
/-! AAPT 2023 PhysicsBowl Q27, p.6. Ideal swing from rest at 60°,
length 2m, g=10. c=cos θ in [1/2,1] on the swing; energy and radial force
equations. Maximum tension occurs at bottom. The model proves maximum
permitted mass under the stated ideal 20N tension limit; no real-world load advice.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=6 -/
namespace PhysicsPilot.Range0051_0100.N0070
theorem tension (m c v T : ℝ) (_hm:0<m)
    (energy:m*v^2/2=m*10*2*(c-1/2))
    (radial:T-m*10*c=m*v^2/2) : T=10*m*(3*c-1) := by
  nlinarith [energy,radial]
theorem maximum_mass (m:ℝ) (hm:0<m) :
    (∀ c:ℝ, 1/2≤c → c≤1 → 10*m*(3*c-1)≤20) ↔ m≤1 := by
  constructor
  · intro h
    have h1:=h 1 (by norm_num) le_rfl
    linarith
  · intro h c _hc hc'
    have hp:0≤m*(1-c) := mul_nonneg hm.le (sub_nonneg.mpr hc')
    nlinarith
theorem bottom_witness : (1:ℝ)*(Real.sqrt 20)^2/2=1*10*2*(1-1/2) ∧
    (20:ℝ)-1*10*1=1*(Real.sqrt 20)^2/2 := by norm_num [Real.sq_sqrt (show (0:ℝ)≤20 by norm_num)]
#print axioms tension
#print axioms maximum_mass
#print axioms bottom_witness
end PhysicsPilot.Range0051_0100.N0070
