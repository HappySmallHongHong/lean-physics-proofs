import Mathlib.Tactic
/-! AAPT 2025 PhysicsBowl Q43, p.11.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=11
Paraxial thin positive lens, distances in metres. Use signed image distance
s' (negative for a virtual image) and signed lateral magnification M
(positive upright; M>1 larger). Object distance s satisfies 0<s<f.
Thin-lens equation in nonzero-denominator product form, magnification
from similar triangles M*s=-s'. Derive signs, formulas, and uniqueness. -/
namespace PhysicsPilot.Range0001_0050.N0012

theorem virtual_upright (f s si mag : ℝ) (hs : 0<s) (hinside : s<f)
    (hlens : f*(s+si)=s*si) (hm : mag*s= -si) :
    si= -f*s/(f-s) ∧ mag=f/(f-s) ∧ si<0 ∧ 1<mag := by
  have hf : 0<f := lt_trans hs hinside
  have hd : 0<f-s := sub_pos.mpr hinside
  have hsi : si= -f*s/(f-s) := by
    apply (eq_div_iff (ne_of_gt hd)).mpr
    nlinarith only [hlens]
  have hmag : mag=f/(f-s) := by
    apply (eq_div_iff (ne_of_gt hd)).mpr
    have h2 : si*(f-s)= -f*s := (eq_div_iff (ne_of_gt hd)).mp hsi
    have hprod : (mag*(f-s)-f)*s=0 := by
      nlinarith only [h2,congrArg (fun x : ℝ => x*(f-s)) hm]
    rcases mul_eq_zero.mp hprod with h|h
    · linarith
    · linarith
  exact ⟨hsi,hmag,by rw [hsi]; apply div_neg_of_neg_of_pos _ hd; nlinarith [mul_pos hf hs],
    by rw [hmag]; apply (lt_div_iff₀ hd).mpr; linarith⟩

theorem model (f s : ℝ) (_hs : 0<s) (hinside : s<f) :
    ∃ si mag : ℝ, f*(s+si)=s*si ∧ mag*s= -si := by
  refine ⟨-f*s/(f-s), f/(f-s),?_,?_⟩
  · field_simp [ne_of_gt (sub_pos.mpr hinside)]
    ring
  · field_simp [ne_of_gt (sub_pos.mpr hinside)]

#print axioms virtual_upright
#print axioms model
end PhysicsPilot.Range0001_0050.N0012
