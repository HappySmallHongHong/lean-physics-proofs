import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
/-! Materials14(24)7567 Eq1,2 and following Lorenz approximation.
S in μV/K, L=(1.5+exp(-|S|/116))*1e-8 WΩ/K². Fixed positive σ,T; conditional
range for electronic conductivity and lattice residual, not material validation. -/
namespace PhysicsBatch11.WiedemannFranzSeebeckBounds
noncomputable def Lorenz (S : ℝ) := (1.5+Real.exp (-|S|/116))/100000000
noncomputable def elec (S sigma T : ℝ) := Lorenz S*sigma*T
theorem range (S sigma T total : ℝ) (hs : 0<sigma) (ht : 0<T) :
    (1.5/100000000:ℝ)*sigma*T<elec S sigma T ∧
    elec S sigma T≤(2.5/100000000)*sigma*T ∧
    (elec S sigma T=(2.5/100000000)*sigma*T ↔ S=0) ∧
    total-(2.5/100000000)*sigma*T≤total-elec S sigma T ∧
    total-elec S sigma T<total-(1.5/100000000)*sigma*T := by
  have hp := Real.exp_pos (-|S|/116)
  have hex : Real.exp (-|S|/116)≤1 := by
    rw [←Real.exp_zero]; apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg S]
  have hlo : (1.5/100000000:ℝ)<Lorenz S := by unfold Lorenz;linarith
  have hhi : Lorenz S≤2.5/100000000 := by unfold Lorenz;linarith
  have hlow : (1.5/100000000:ℝ)*sigma*T<elec S sigma T := by
    unfold elec; exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlo hs) ht
  have hhigh : elec S sigma T≤(2.5/100000000)*sigma*T := by
    unfold elec; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hs.le) ht.le
  refine ⟨hlow,hhigh,?_,by linarith,by linarith⟩
  unfold elec
  rw [mul_left_inj' ht.ne',mul_left_inj' hs.ne']
  unfold Lorenz
  constructor
  · intro h
    have hh : Real.exp (-|S|/116)=Real.exp 0 := by rw [Real.exp_zero];linarith
    have hh' := Real.exp_injective hh
    exact abs_eq_zero.mp (by linarith)
  · intro h; rw [h,abs_zero,neg_zero,zero_div,Real.exp_zero]; norm_num
#print axioms range
end PhysicsBatch11.WiedemannFranzSeebeckBounds
