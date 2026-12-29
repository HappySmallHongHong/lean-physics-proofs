import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0145
-- AAPT 2018 Q12 p3: diagram R1=10, R4=30 in series with parallel R2=R3=20.
-- Ideal DC circuit; nonzero total current I.
theorem circuit (E I L R vReq : ℝ) (hi : I≠0)
    (hk : I=L+R) (hp : 20*L=20*R)
    (he : E=10*I+20*L+30*I) (hr : E=vReq*I) :
    L=I/2 ∧ R=I/2 ∧ vReq=50 := by
  have hl : L=I/2 := by linarith
  have hR : R=I/2 := by linarith
  have hre : vReq*I=50*I := by rw [←hr,he,hl]; ring
  exact ⟨hl,hR,mul_right_cancel₀ hi hre⟩
#print axioms circuit
end PhysicsPilot.Range0101_0150.N0145
