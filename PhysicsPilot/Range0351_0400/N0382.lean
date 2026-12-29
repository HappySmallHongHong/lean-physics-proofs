import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Passive stellar polarization spectral curve and exact reciprocal symmetry. -/
-- Primary source: https://iopscience.iop.org/article/10.3847/1538-4357/ac0050
namespace PhysicsPilot.Range0351_0400.N0382
noncomputable section

def curve (w p K : ℝ) := Real.exp (-K*(Real.log (w/p))^2)
theorem upper_iff (w p K : ℝ) (hw : 0<w) (hp : 0<p) (hK : 0<K) : curve w p K≤1 ∧ (curve w p K=1 ↔ w=p) := by
  unfold curve
  have hn : -K*(Real.log (w/p))^2≤0 := by nlinarith [sq_nonneg (Real.log (w/p))]
  refine ⟨by simpa using Real.exp_le_exp.mpr hn,?_⟩
  rw [←Real.exp_zero,Real.exp_eq_exp]
  constructor
  · intro h
    have hz : (Real.log (w/p))^2=0 := by
      apply (mul_left_cancel₀ (show -K≠0 by linarith))
      simpa using h
    have hl := pow_eq_zero hz
    have hh := Real.exp_log (div_pos hw hp)
    rw [hl,Real.exp_zero] at hh
    exact (div_eq_one_iff_eq (ne_of_gt hp)).mp hh.symm
  · rintro rfl
    simp [ne_of_gt hp]
theorem reciprocity (w p K : ℝ) (hw : 0<w) (hp : 0<p) : curve (p^2/w) p K=curve w p K := by
  unfold curve
  have h : (p^2/w)/p=(w/p)⁻¹ := by field_simp [ne_of_gt hw,ne_of_gt hp]; ring
  rw [h,Real.log_inv,neg_sq]

theorem reciprocal_or_same (w z p K : ℝ) (hw : 0<w) (hz : 0<z) (hp : 0<p) (hK : 0<K)
    (h : curve w p K=curve z p K) : z=w ∨ z=p^2/w := by
  unfold curve at h
  rw [Real.exp_eq_exp] at h
  have he : (Real.log (w/p))^2=(Real.log (z/p))^2 := by nlinarith
  have hh : (Real.log (w/p)-Real.log (z/p))*(Real.log (w/p)+Real.log (z/p))=0 := by nlinarith
  rcases mul_eq_zero.mp hh with h1|h2
  · left
    have hlog : Real.log (w/p)=Real.log (z/p) := by linarith
    have he := congrArg Real.exp hlog
    rw [Real.exp_log (div_pos hw hp),Real.exp_log (div_pos hz hp)] at he
    exact ((div_left_inj' (ne_of_gt hp)).mp he).symm
  · right
    have hlog : Real.log (z/p)=-Real.log (w/p) := by linarith
    rw [←Real.log_inv] at hlog
    have he := congrArg Real.exp hlog
    rw [Real.exp_log (div_pos hz hp),Real.exp_log (inv_pos.mpr (div_pos hw hp))] at he
    apply (eq_div_iff (ne_of_gt hw)).mpr
    field_simp [ne_of_gt hw,ne_of_gt hp] at he
    nlinarith

end
#print axioms reciprocal_or_same
#print axioms upper_iff
#print axioms reciprocity
end PhysicsPilot.Range0351_0400.N0382
