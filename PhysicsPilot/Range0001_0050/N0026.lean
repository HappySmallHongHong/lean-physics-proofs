import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Fadero et al., J Cell Biol 217(5) (2018), doi:10.1083/jcb.201710087.
Eq. (8), real-valued tilt relation in biological light-sheet microscopy.
The inverse sine relation is used on its physical domain. -/
namespace PhysicsPilot.Range0001_0050.N0026

noncomputable def coefficient (lam : ℝ) : ℝ :=
  Real.sqrt (2*Real.log 2)*lam/Real.pi
noncomputable def tilt (lam w : ℝ) : ℝ := Real.arcsin (coefficient lam / w)

theorem positive_coefficient (lam : ℝ) (hl : 0<lam) :
    0<coefficient lam := by
  unfold coefficient
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  positivity

theorem width_tilt (lam w : ℝ) (hw : 0<w) (hl : 0<lam)
    (hfit : coefficient lam ≤ w) :
    w*Real.sin (tilt lam w) = coefficient lam := by
  have hpos := positive_coefficient lam hl
  have h₁ : -1 ≤ coefficient lam/w := by
    have : 0 ≤ coefficient lam/w := by positivity
    linarith
  have h₂ : coefficient lam/w ≤ 1 := by rw [div_le_iff₀ hw]; simpa using hfit
  rw [tilt, Real.sin_arcsin h₁ h₂]
  field_simp

theorem tilt_decreases (lam w₁ w₂ : ℝ) (hl : 0<lam)
    (h₁ : 0<w₁) (h₁₂ : w₁<w₂)
    (hfit : coefficient lam ≤ w₁) :
    tilt lam w₂ < tilt lam w₁ := by
  have hpos := positive_coefficient lam hl
  have h₂ : 0<w₂ := lt_trans h₁ h₁₂
  have hleft : -1 ≤ coefficient lam/w₂ := by
    have : 0 ≤ coefficient lam/w₂ := by positivity
    linarith
  have hright : coefficient lam/w₁ ≤ 1 := by rw [div_le_iff₀ h₁]; simpa using hfit
  have hstrict : coefficient lam/w₂ < coefficient lam/w₁ := by
    exact div_lt_div_of_pos_left hpos h₁ h₁₂
  unfold tilt
  exact Real.arcsin_lt_arcsin hleft hstrict hright

#print axioms width_tilt
#print axioms tilt_decreases
#print axioms positive_coefficient

end PhysicsPilot.Range0001_0050.N0026
