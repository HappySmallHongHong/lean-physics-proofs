import Mathlib.Tactic
/-! Energies 15 (2022) 8895 Eqs10–11, fixed ambient/reference
temperatures, Pstc,Wstc>0, γ<0 and NOCT>20. Conditional quadratic model. -/
namespace PhysicsPilot.Range0201_0250.N0217
noncomputable def power (K gamma T Tref N W : ℝ) :=
  K*W*(1+gamma*(T+(N-20)/800*W-Tref))
theorem midpoint_gap (K gamma T Tref N x y : ℝ)
    (hK:0<K) (hg:gamma<0) (hN:20<N) (hxy:x≠y) :
    power K gamma T Tref N ((x+y)/2) -
      (power K gamma T Tref N x+power K gamma T Tref N y)/2
      = K*(-gamma)*(N-20)*(x-y)^2/3200 ∧
    0 < power K gamma T Tref N ((x+y)/2) -
      (power K gamma T Tref N x+power K gamma T Tref N y)/2 := by
  have h : power K gamma T Tref N ((x+y)/2) -
      (power K gamma T Tref N x+power K gamma T Tref N y)/2
      = K*(-gamma)*(N-20)*(x-y)^2/3200 := by unfold power; ring
  refine ⟨h,?_⟩
  rw [h]
  exact div_pos (mul_pos (mul_pos (mul_pos hK (neg_pos.mpr hg)) (sub_pos.mpr hN))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) (by norm_num)
#print axioms midpoint_gap
end PhysicsPilot.Range0201_0250.N0217
