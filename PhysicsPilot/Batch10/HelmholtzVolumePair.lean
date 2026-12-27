import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! Sensors 10(12)10663 Eqs1–3: ideal Helmholtz frequency and cavity displacement volume. Normalize common positive geometry/effective port factor K; two positive empty/loaded readings recover fractional displaced volume and strictly increase frequency for nonzero displacement. -/
namespace PhysicsPilot.Batch10.HelmholtzVolumePair
theorem ratio (K V W f F : ℝ) (_hK : 0<K) (hV : 0<V) (hW : 0<W) (_hWV : W<V)
    (hf : 0<f) (hF : 0<F) (h0 : f^2*V=K) (h1 : F^2*(V-W)=K) :
    W/V=1-(f/F)^2 ∧ f<F := by
  have h : V*F^2-W*F^2=V*f^2 := by nlinarith
  refine ⟨?_,?_⟩
  · field_simp
    nlinarith
  · by_contra! hn
    have hp : 0<F^2*W := by positivity
    have hq : 0≤(f^2-F^2)*V := mul_nonneg (by nlinarith) hV.le
    nlinarith
#print axioms ratio
end PhysicsPilot.Batch10.HelmholtzVolumePair
