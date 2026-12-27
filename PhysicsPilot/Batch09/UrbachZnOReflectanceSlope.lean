import Mathlib.Tactic
namespace PhysicsPilot.Batch09.UrbachZnOReflectanceSlope
-- https://www.mdpi.com/1996-1944/16/6/2159 Eq2 (optical K-M transform)
-- and Eq5 (Urbach tail), using F(R) in place of absorption as the paper does.
-- Distinct from the existing B06 K-M reflectance theorem: infer tail energy from
-- two positive subunit reflectances and ordered photon energies, no Tauc gap.
theorem tail_energy (R1 R2 E1 E2 U C : ℝ)
    (hr1 : 0<R1) (hR1 : R1<1) (hr2 : 0<R2) (hR2 : R2<1)
    (hU : 0<U) (hC : 0<C) (hE : E1<E2)
    (h1 : (1-R1)^2/(2*R1)=C*Real.exp (E1/U))
    (h2 : (1-R2)^2/(2*R2)=C*Real.exp (E2/U)) :
    Real.log (((1-R2)^2*(2*R1))/((1-R1)^2*(2*R2)))=(E2-E1)/U ∧
    0<Real.log (((1-R2)^2*(2*R1))/((1-R1)^2*(2*R2))) ∧
    U=(E2-E1)/Real.log (((1-R2)^2*(2*R1))/((1-R1)^2*(2*R2))) := by
  have hf1 : 0<(1-R1)^2/(2*R1) := div_pos (pow_pos (sub_pos.mpr hR1) _) (by positivity)
  have hf2 : 0<(1-R2)^2/(2*R2) := div_pos (pow_pos (sub_pos.mpr hR2) _) (by positivity)
  have hratio : ((1-R2)^2*(2*R1))/((1-R1)^2*(2*R2)) =
      ((1-R2)^2/(2*R2))/((1-R1)^2/(2*R1)) := by
    field_simp [ne_of_gt hr1,ne_of_gt hr2,ne_of_gt (sub_pos.mpr hR1),hf1.ne']
    ring_nf
    simp
  have hl : Real.log (((1-R2)^2*(2*R1))/((1-R1)^2*(2*R2)))=(E2-E1)/U := by
    rw [hratio,Real.log_div hf2.ne' hf1.ne',h2,h1,Real.log_mul hC.ne' (Real.exp_pos _).ne',
      Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    ring
  refine ⟨hl,by rw [hl]; exact div_pos (sub_pos.mpr hE) hU,?_⟩
  rw [hl]
  field_simp [ne_of_gt (sub_pos.mpr hE),hU.ne']
#print axioms tail_energy
end PhysicsPilot.Batch09.UrbachZnOReflectanceSlope
