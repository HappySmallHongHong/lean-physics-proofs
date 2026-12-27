import Mathlib.Tactic
namespace PhysicsPilot.Batch09.KriegerMooneyStarch
-- https://www.mdpi.com/2504-5377/7/3/52 Eqs4,5. Relative viscosity models only.
-- The source notes neither fit is satisfactory: we compare model curves on 0<φ<φm.
theorem comparison (phi m : ℝ) (hp : 0<phi) (hm : phi<m) :
    (1-phi/m)^(-2.5*m) < Real.exp (2.5*phi/(1-phi/m)) := by
  have hm0 : 0<m := by linarith
  have hx : 0<1-phi/m := by
    have := (div_lt_one (by positivity : 0<m)).2 hm
    linarith
  have hne : (1-phi/m)⁻¹≠1 := by
    intro he
    have hh := (inv_eq_iff_eq_inv).mp he
    simp at hh
    exact hh.elim hp.ne' hm0.ne'
  have hl := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx) hne
  rw [Real.log_inv] at hl
  have hmul := mul_lt_mul_of_pos_left hl (show 0<2.5*m by positivity)
  have heq : 2.5*m*((1-phi/m)⁻¹-1)=2.5*phi/(1-phi/m) := by
    field_simp [ne_of_gt hm0, ne_of_gt (sub_pos.mpr hm)]
    ring
  rw [heq] at hmul
  rw [←Real.exp_log (Real.rpow_pos_of_pos hx (-2.5*m)),Real.log_rpow hx]
  apply Real.exp_lt_exp.mpr
  linarith
#print axioms comparison
end PhysicsPilot.Batch09.KriegerMooneyStarch
