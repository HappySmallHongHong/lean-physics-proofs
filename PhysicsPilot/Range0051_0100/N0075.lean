import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Sensors 23 (2023) 6499, Eq. 7–9; DOI 10.3390/s23146499.
Paired fiber Bragg grating normalized wavelength shifts in small perturbations.
Prove exact compensation, identifiability and exact mismatch error.
Only the model with common calibrated sensitivity is represented. -/
namespace PhysicsPilot.Range0051_0100.N0075

def measurements (k a b e Tm Tc lm lc : ℝ) : ℝ × ℝ :=
  (lm*(k*(e+a*Tm)+b*Tm),lc*((k*a+b)*Tc))

noncomputable def estimate (k lm lc dm dc : ℝ) : ℝ :=
  (dm/lm-dc/lc)/k

theorem compensation_error (k a b e Tm Tc lm lc : ℝ)
    (hk : k ≠ 0) (hm : lm ≠ 0) (hc : lc ≠ 0) :
    estimate k lm lc (measurements k a b e Tm Tc lm lc).1
      (measurements k a b e Tm Tc lm lc).2 =
      e + (k*a+b)*(Tm-Tc)/k := by
  unfold estimate measurements
  dsimp
  field_simp [hk,hm,hc]
  ring

theorem exact_compensation (k a b e T lm lc : ℝ)
    (hk : k ≠ 0) (hm : lm ≠ 0) (hc : lc ≠ 0) :
    estimate k lm lc (measurements k a b e T T lm lc).1
      (measurements k a b e T T lm lc).2=e := by
  rw [compensation_error _ _ _ _ _ _ _ _ hk hm hc]
  ring

theorem identify_both (k a b lm lc e₁ T₁ e₂ T₂ : ℝ)
    (hk : k ≠ 0) (hm : lm ≠ 0) (hc : lc ≠ 0) (ht : k*a+b ≠ 0)
    (h : measurements k a b e₁ T₁ T₁ lm lc =
      measurements k a b e₂ T₂ T₂ lm lc) : e₁=e₂ ∧ T₁=T₂ := by
  have H := congrArg (fun p : ℝ × ℝ => estimate k lm lc p.1 p.2) h
  dsimp only at H
  rw [exact_compensation _ _ _ _ _ _ _ hk hm hc,
      exact_compensation _ _ _ _ _ _ _ hk hm hc] at H
  refine ⟨H,?_⟩
  have Ht := congrArg Prod.snd h
  simp only [measurements] at Ht
  exact mul_left_cancel₀ ht (mul_left_cancel₀ hc Ht)

#print axioms compensation_error
#print axioms exact_compensation
#print axioms identify_both
end PhysicsPilot.Range0051_0100.N0075
