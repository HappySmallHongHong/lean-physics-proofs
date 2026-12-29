import Mathlib.Tactic
/-! AAPT 2025 PhysicsBowl Q46, p.11.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=11
Two positive ideal DC resistors across the same nonzero ideal supply.
V in volts, I in amperes, R in ohms, P=VI in watts; branch Ohm law.
Derive the power-resistance product constant from both laws and the
fourfold-power condition iff the other resistance is one quarter. -/
namespace PhysicsPilot.Range0001_0050.N0013

theorem power_ratio (V rA rB iA iB pA pB k : ℝ)
    (hV : V≠0) (_hrA : 0<rA) (hrB : 0<rB)
    (hVA : V=iA*rA) (hVB : V=iB*rB)
    (hpA : pA=V*iA) (hpB : pB=V*iB) :
    pB=k*pA ↔ rA=k*rB := by
  have hA : pA*rA=V^2 := by rw [hpA]; linear_combination -V*hVA
  have hB : pB*rB=V^2 := by rw [hpB]; linear_combination -V*hVB
  have hpa : pA≠0 := by
    intro hp
    rw [hp,zero_mul] at hA
    exact hV (by nlinarith)
  constructor
  · intro h
    rw [h] at hB
    have H : pA*(rA-k*rB)=0 := by nlinarith only [hA,hB]
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hpa)
  · intro h
    rw [h] at hA
    have H : (pB-k*pA)*rB=0 := by nlinarith only [hA,hB]
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (ne_of_gt hrB))

theorem fourfold (V rA rB iA iB pA pB : ℝ)
    (hV : V≠0) (hrA : 0<rA) (hrB : 0<rB)
    (hVA : V=iA*rA) (hVB : V=iB*rB) (hpA : pA=V*iA) (hpB : pB=V*iB) :
    pB=4*pA ↔ rB=rA/4 := by
  rw [power_ratio V rA rB iA iB pA pB 4 hV hrA hrB hVA hVB hpA hpB]
  constructor <;> intro h <;> linarith

#print axioms power_ratio
#print axioms fourfold
end PhysicsPilot.Range0001_0050.N0013
