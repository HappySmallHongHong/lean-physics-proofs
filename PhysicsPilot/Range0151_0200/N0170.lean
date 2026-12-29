import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! AAPT 2017 Q36 p8: shortest closed-tube resonance length L=v/(4f); use two distinct positive tuning fork frequencies and any exact affine fit of L vs reciprocal f. Slope v/4, intercept zero. -/
namespace PhysicsPilot.Range0151_0200.N0170
theorem fit (v f g L M slope intercept : ℝ)
    (hf : 0<f) (hg : 0<g) (hne : f≠g)
    (hL : 4*f*L=v) (hM : 4*g*M=v)
    (hl : L=slope/f+intercept) (hm : M=slope/g+intercept) :
    v=4*slope ∧ intercept=0 := by
  rw [hl] at hL; rw [hm] at hM
  have h₁ : 4*slope+4*f*intercept=v := by
    calc
      _ = 4*f*(slope/f+intercept) := by field_simp; ring
      _ = _ := hL
  have h₂ : 4*slope+4*g*intercept=v := by
    calc
      _ = 4*g*(slope/g+intercept) := by field_simp; ring
      _ = _ := hM
  have hz : (f-g)*intercept=0 := by nlinarith
  have hi := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by simpa [hi] using h₁.symm,hi⟩
#print axioms fit
end PhysicsPilot.Range0151_0200.N0170
