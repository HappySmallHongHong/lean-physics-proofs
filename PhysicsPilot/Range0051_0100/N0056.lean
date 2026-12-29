import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Controlling Shapes in a Coaxial Flow Focusing Microfluidic Device:
Experiments and Theory, Micromachines 11 (2020) 85, §§3.1, equations (1)–(3).
https://www.mdpi.com/2072-666x/11/1/85
Positive lengths and viscosity, fully miscible same-viscosity idealized
steady laminar flow, source's square-channel coefficient 28.3. We derive
the exact geometrical flow-ratio relation from equality of pressure drops,
and diameter scaling at fixed aspect ratio. No experimental fit asserted. -/
namespace PhysicsPilot.Range0051_0100.N0056

noncomputable def ellipseDrop (μ L x y Q : ℝ) :=
  64*μ*L*(1+(x/y)^2)/(x^3*y*Real.pi)*Q
noncomputable def squareDrop (μ L X Q : ℝ) := (283/10)*μ*L/X^4*Q
noncomputable def shape (x y : ℝ) := x^3*y/(1+(x/y)^2)

theorem pressure_match_iff (μ L x y X Qi Qt : ℝ)
    (hμ : 0<μ) (hL : 0<L) (hx : 0<x) (hy : 0<y) (hX : 0<X) (hQt : 0<Qt) :
    ellipseDrop μ L x y Qi = squareDrop μ L X Qt ↔
      shape x y = (64*X^4/((283/10)*Real.pi))*(Qi/Qt) := by
  have hπ := Real.pi_pos
  have hd : 0<1+(x/y)^2 := by positivity
  unfold ellipseDrop squareDrop shape
  constructor <;> intro h <;>
    field_simp [ne_of_gt hμ,ne_of_gt hL,ne_of_gt hx,ne_of_gt hy,ne_of_gt hX,
      ne_of_gt hQt,ne_of_gt hπ,ne_of_gt hd] at h ⊢
  · apply mul_left_cancel₀ (show μ*L≠0 by positivity)
    linear_combination -h
  · linear_combination -(μ*L)*h

theorem shape_scale (x y c : ℝ) (hy : 0<y) (hc : 0<c) :
    shape (c*x) (c*y)=c^4*shape x y := by
  unfold shape
  have H : c*x/(c*y)=x/y := by field_simp [ne_of_gt hc,ne_of_gt hy]; ring
  rw [H]
  ring

theorem fixed_aspect_unique (r y₁ y₂ : ℝ) (hr : 0<r) (h1 : 0<y₁) (h2 : 0<y₂)
    (h : shape (r*y₁) y₁=shape (r*y₂) y₂) : y₁=y₂ := by
  have hratio1 : r*y₁/y₁=r := by field_simp [ne_of_gt h1]
  have hratio2 : r*y₂/y₂=r := by field_simp [ne_of_gt h2]
  unfold shape at h
  rw [hratio1,hratio2] at h
  have hd : 0<1+r^2 := by positivity
  have H : r^3*y₁^4=r^3*y₂^4 := by
    apply (div_left_inj' (ne_of_gt hd)).mp
    convert h using 1 <;> ring
  have hY : y₁^4=y₂^4 := mul_left_cancel₀ (by positivity : r^3≠0) H
  exact (pow_left_inj₀ h1.le h2.le (by decide : 4≠0)).mp hY

#print axioms pressure_match_iff
#print axioms shape_scale
#print axioms fixed_aspect_unique
end PhysicsPilot.Range0051_0100.N0056
