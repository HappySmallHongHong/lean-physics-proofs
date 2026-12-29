import Mathlib.Tactic

/-! Materials 15 (2022) 3112, Eq. (2),(4). Mathematical cosine comparison for homogeneous roughness r and trapped-air fraction 1-f, fixed intrinsic cosine c. Does not establish actual metastable wetting state. https://www.mdpi.com/1996-1944/15/9/3112 -/
namespace PhysicsPilot.Range0051_0100.N0096
noncomputable def wenzel (r c:ℝ):ℝ := r*c
noncomputable def cassie (r c f:ℝ):ℝ := r*f*c+f-1
theorem gap (r c f:ℝ) : wenzel r c-cassie r c f=(1-f)*(1+r*c) := by
  unfold wenzel cassie; ring
theorem physical_cosines (r c f:ℝ) (hr:1≤r) (hc:c≤0) (hf:0≤f) (hf':f≤1)
    (hw: -1≤r*c) :
    -1≤cassie r c f ∧ cassie r c f≤wenzel r c ∧ wenzel r c≤1 := by
  have hr0:0≤r := by linarith
  have hw0:r*c≤0 := mul_nonpos_of_nonneg_of_nonpos hr0 hc
  have hc1:0≤1+r*c := by linarith
  have hp:0≤f*(1+r*c) := mul_nonneg hf hc1
  have hs:0≤(1-f)*(1+r*c) := mul_nonneg (by linarith) hc1
  unfold cassie wenzel at *
  constructor
  · nlinarith
  constructor
  · nlinarith
  · linarith
theorem strict_wetting_compare (r c f:ℝ) (hf:f<1) (hw: -1<r*c) :
    cassie r c f<wenzel r c := by
  have hp:0<(1-f)*(1+r*c) := mul_pos (by linarith) (by linarith)
  rw [← gap] at hp
  linarith
theorem equal_cosines_iff (r c f:ℝ) :
    cassie r c f=wenzel r c ↔ f=1 ∨ r*c= -1 := by
  have hg:=gap r c f
  constructor
  · intro he
    have hm:(1-f)*(1+r*c)=0 := by linarith
    rcases mul_eq_zero.mp hm with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h|h)
    · subst f; unfold cassie wenzel; ring
    · have hz:1+r*c=0 := by linarith
      rw [hz,mul_zero] at hg
      linarith
#print axioms gap
#print axioms physical_cosines
#print axioms strict_wetting_compare
#print axioms equal_cosines_iff
end PhysicsPilot.Range0051_0100.N0096
