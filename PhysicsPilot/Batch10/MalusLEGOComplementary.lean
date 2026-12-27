import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! Physics 7(4)67 Eq2: ideal Malus law in school polarizer experiment, independent constant common affine detector offset and gain extension. Complementary angle pair sums to aligned+crossed signal, identifies background-normalized ratio. -/
namespace PhysicsPilot.Batch10.MalusLEGOComplementary
noncomputable def reading (g b I θ : ℝ) := b+g*I*Real.cos θ^2
theorem paired (g b I θ : ℝ) :
    reading g b I θ+reading g b I (Real.pi/2-θ)=
      reading g b I 0+reading g b I (Real.pi/2) := by
  unfold reading
  rw [Real.cos_pi_div_two_sub,Real.cos_zero,Real.cos_pi_div_two]
  calc
    _ = 2*b+g*I*(Real.sin θ^2+Real.cos θ^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
theorem normalized (g b I θ : ℝ) (hg : 0<g) (hI : 0<I) :
    (reading g b I θ-reading g b I (Real.pi/2))/
    (reading g b I 0-reading g b I (Real.pi/2))=Real.cos θ^2 := by
  unfold reading
  rw [Real.cos_zero,Real.cos_pi_div_two]
  have h : b+g*I*(1:ℝ)^2-(b+g*I*0^2)=g*I := by ring
  rw [h]
  field_simp
#print axioms paired
#print axioms normalized
end PhysicsPilot.Batch10.MalusLEGOComplementary
