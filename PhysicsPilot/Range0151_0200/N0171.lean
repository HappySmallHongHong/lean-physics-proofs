import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! AAPT 2017 Q39 p9: subsonic source, fixed positive wave speed and emission frequency; behind/front wavelength ratio 1.50, solve v_s/v=1/5; same Doppler model also yields received frequency ratio. -/
namespace PhysicsPilot.Range0151_0200.N0171
theorem source (v s f behind front : ℝ) (hv : 0<v) (hs : 0<s) (_hsub : s<v)
    (hf : 0<f) (hb : f*behind=v+s) (hfront : f*front=v-s)
    (h : behind=3*front/2) :
    s=v/5 ∧ 0<front ∧ 0<behind ∧ v/front=3*(v/behind)/2 := by
  have hx : 0<front := by nlinarith
  have hy : 0<behind := by linarith
  have heq : s=v/5 := by
    rw [h] at hb
    nlinarith
  exact ⟨heq,hx,hy,by rw [h]; field_simp; ring⟩
#print axioms source
end PhysicsPilot.Range0151_0200.N0171
