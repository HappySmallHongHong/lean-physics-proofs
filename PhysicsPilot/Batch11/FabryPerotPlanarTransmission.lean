import Mathlib.Tactic
/-! Sensors17(8)1748 Eq2 planar equal lossless mirrors with normal incidence.
s represents sin²(δ/2) in [0,1]. Exact normalized transmission complement
and extrema at phase factors. Not mirror fabrication or real cavity design. -/
namespace PhysicsBatch11.FabryPerotPlanarTransmission
noncomputable def trans (R s : ℝ) := (1-R)^2/((1-R)^2+4*R*s)
theorem extinction (R s : ℝ) (hR : 0<R) (hR1 : R<1) (hs : 0≤s) (hs1 : s≤1) :
    (1-R)^2/(1+R)^2≤trans R s ∧ trans R s≤1 ∧
    (trans R s=1 ↔ s=0) ∧ (trans R s=(1-R)^2/(1+R)^2 ↔ s=1) := by
  have ht : 0<(1-R)^2 := sq_pos_of_ne_zero (by linarith)
  have hd : 0<(1-R)^2+4*R*s := by positivity
  have hd2 : 0<(1+R)^2 := by positivity
  have hcap : (1-R)^2+4*R*s≤(1+R)^2 := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hs1)]
  unfold trans
  refine ⟨div_le_div_of_nonneg_left ht.le hd hcap, (div_le_iff₀ hd).2 (by nlinarith), ?_, ?_⟩
  · rw [div_eq_iff hd.ne']
    constructor <;> intro h
    · have h0 : R*s=0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hR.ne'
    · rw [h]; ring
  · rw [div_eq_div_iff hd.ne' hd2.ne']
    constructor
    · intro h
      have hh : (1-R)^2*((1+R)^2-((1-R)^2+4*R*s))=0 := by linarith
      have h0 := (mul_eq_zero.mp hh).resolve_left ht.ne'
      have h1 : R*(1-s)=0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hR.ne') |>.symm
    · intro h; rw [h]; ring
#print axioms extinction
end PhysicsBatch11.FabryPerotPlanarTransmission
