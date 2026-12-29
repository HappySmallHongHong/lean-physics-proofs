import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
/- Source: https://hajim.rochester.edu/ece/sites/gsharma/ciede2000/ciede2000noteCRNA.pdf?origin=publication_detail#page=2
Sharma, Wu and Dalal 2005 CIEDE2000 color-difference formula,
Eqs17,21,22 as normalized cross term and rotation coefficient; cross coefficient
R_T=−sin(2Δθ) R_C, R_C=2√(C^7/(C^7+25^7)).
The angle argument theta is in radians; C denotes the modified mean chroma.
This model proves positivity of the square expression for any finite C≥0,
not the triangle inequality or complete color perceptual model. -/
namespace PhysicsPilot.Range0301_0350.N0304
noncomputable def rotation (C theta : ℝ) :=
  -Real.sin (2*theta)*(2*Real.sqrt (C^7/(C^7+25^7)))
def radicand (r u v w : ℝ) := u^2+v^2+w^2+r*v*w
theorem rotation_bound (C theta : ℝ) (hC:0≤C) : |rotation C theta|<2 := by
  have hp:0≤C^7:=pow_nonneg hC _
  have hden:0<C^7+25^7:=by positivity
  have hf:0≤C^7/(C^7+25^7):=by positivity
  have hg:C^7/(C^7+25^7)<1 := (div_lt_iff₀ hden).2 (by linarith)
  have hs:Real.sqrt (C^7/(C^7+25^7))<1 := by
    simpa using Real.sqrt_lt_sqrt hf hg
  have ht:|Real.sin (2*theta)|≤1:=Real.abs_sin_le_one _
  have hq:0≤2*Real.sqrt (C^7/(C^7+25^7)):=by positivity
  unfold rotation
  rw [abs_mul,abs_neg,abs_of_nonneg hq]
  have hle := mul_le_mul_of_nonneg_right ht hq
  linarith
theorem exact_square_completion (r u v w : ℝ) :
    radicand r u v w=u^2+(v+r*w/2)^2+(1-r^2/4)*w^2 := by unfold radicand;ring
theorem zero_iff (r u v w : ℝ) (hr:|r|<2) :
    0≤radicand r u v w ∧ (radicand r u v w=0 ↔ u=0 ∧ v=0 ∧ w=0) := by
  have hrs:=abs_lt.mp hr
  have hh:0<1-r^2/4:=by nlinarith [mul_pos (by linarith : 0<2-r) (by linarith : 0<2+r)]
  rw [exact_square_completion]
  have h0:0≤u^2:=sq_nonneg _
  have h1:0≤(v+r*w/2)^2:=sq_nonneg _
  have h2:0≤(1-r^2/4)*w^2:=by positivity
  refine ⟨by linarith,?_⟩
  constructor
  · intro he
    have hsq:(1-r^2/4)*w^2=0:=by linarith
    have hw:w=0:=by have h3: w^2=0:=(mul_eq_zero.mp hsq).resolve_left hh.ne';nlinarith
    have hu:u=0:=by nlinarith
    rw [hw] at he
    have hv:v=0:=by nlinarith
    exact ⟨hu,hv,hw⟩
  · rintro ⟨rfl,rfl,rfl⟩
    ring
theorem source_nonnegative (C theta u v w : ℝ) (hC:0≤C) :
    0≤radicand (rotation C theta) u v w ∧
    (radicand (rotation C theta) u v w=0 ↔ u=0 ∧ v=0 ∧ w=0) :=
  zero_iff _ _ _ _ (rotation_bound C theta hC)
#print axioms rotation_bound
#print axioms exact_square_completion
#print axioms zero_iff
#print axioms source_nonnegative
end PhysicsPilot.Range0301_0350.N0304
