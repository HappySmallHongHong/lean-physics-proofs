import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! Water 16(1)163 Eqs1,2,4,6; rectangular approximation hydraulic radius D*R/(R+2), width/depth ratio R>0. Exact relative hydraulic-radius shortfall and bound for R≥120, not field flow prediction. -/
namespace PhysicsPilot.Batch10.AnastomosingRiverShape
noncomputable def radius (D R : ℝ) := D*R/(R+2)
theorem deficit (D R : ℝ) (hD : 0<D) (hR : 0<R) :
    0<radius D R ∧ radius D R<D ∧
    (D-radius D R)/D=2/(R+2) := by
  have hp : 0<R+2 := by positivity
  have h : radius D R*(R+2)=D*R := by unfold radius; field_simp
  refine ⟨by unfold radius; positivity,?_,?_⟩
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp.le]
  · unfold radius
    field_simp
    ring
theorem wide_limit (D R : ℝ) (hD : 0<D) (hR : 120≤R) :
    (D-radius D R)/D≤1/61 := by
  rw [(deficit D R hD (by linarith)).2.2]
  apply (div_le_iff₀ (by linarith : 0<R+2)).2
  linarith
#print axioms deficit
#print axioms wide_limit
end PhysicsPilot.Batch10.AnastomosingRiverShape
