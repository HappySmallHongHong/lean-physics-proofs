import Mathlib.Tactic

/-! AAPT PhysicsBowl 2025 Q29, p.7: ideal two blocks and a compressed spring.
SI numerical values. Momentum conservation and total mechanical energy conservation, including initial
elastic potential energy and a fully released spring, are the model assumptions.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=7 -/
namespace PhysicsPilot.Range0001_0050.N0002

theorem compression (v x : ℝ) (hx : 0 ≤ x)
    (hm : 10*3 = 6*v)
    (he : (1/2:ℝ)*10*3^2 + (1/2:ℝ)*540*x^2 = (1/2:ℝ)*6*v^2) :
    v = 5 ∧ x = 1/3 := by
  have hv : v = 5 := by linarith
  subst v
  refine ⟨rfl,?_⟩
  have hx2 : x^2 = (1/3:ℝ)^2 := by nlinarith
  have hfactor : (x-1/3)*(x+1/3) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfactor with h | h
  · linarith
  · linarith

theorem model : ∃ v x : ℝ, 0 ≤ x ∧ 10*3 = 6*v ∧
    (1/2:ℝ)*10*3^2 + (1/2:ℝ)*540*x^2 = (1/2:ℝ)*6*v^2 := by
  refine ⟨5,1/3,?_⟩
  norm_num

#print axioms compression
#print axioms model
end PhysicsPilot.Range0001_0050.N0002
