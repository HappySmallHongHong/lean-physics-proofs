import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! Entropy 24(4)479 Eqs16–17: low-temperature C=γT+βT³. Two positive distinct temperatures identify electronic and phonon coefficients from normalized C/T linear plot in T². -/
namespace PhysicsPilot.Batch10.DebyeElectronicPhonon
theorem identify (γ β T U C D : ℝ) (hT : 0<T) (hU : T<U)
    (hC : C=γ*T+β*T^3) (hD : D=γ*U+β*U^3) :
    β=(D/U-C/T)/(U^2-T^2) ∧ γ=C/T-β*T^2 := by
  have hu : 0<U := by linarith
  have hp : 0<U^2-T^2 := by nlinarith
  have hc : C/T=γ+β*T^2 := by rw [hC]; field_simp; ring
  have hd : D/U=γ+β*U^2 := by rw [hD]; field_simp; ring
  rw [hc,hd]
  exact ⟨(eq_div_iff hp.ne').2 (by ring),by ring⟩
#print axioms identify
end PhysicsPilot.Batch10.DebyeElectronicPhonon
