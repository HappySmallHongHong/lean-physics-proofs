import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/- Source: https://www.mdpi.com/2073-445X/13/4/487
Land 13(4)487 Eq3, normalized Tani retention model x=h/h_i ≥ 0.
h_i>0 is the linear-suction inflection scale. The source reports poor empirical performance.
Conditional shape analysis only, not irrigation guidance. -/
namespace PhysicsPilot.Range0251_0300.N0257
noncomputable def sat (x : ℝ) := (1+x)*Real.exp (-x)
theorem slope (x : ℝ) : HasDerivAt sat (-x*Real.exp (-x)) x := by
  have h := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).mul ((hasDerivAt_id x).neg.exp)
  convert h using 1
  simp only [id_eq]
  ring
theorem curvature (x : ℝ) : HasDerivAt (fun y => -y*Real.exp (-y)) ((x-1)*Real.exp (-x)) x := by
  have h := (hasDerivAt_id x).neg.mul ((hasDerivAt_id x).neg.exp)
  convert h using 1
  simp only [id_eq]
  ring
theorem normalized_shape :
    StrictAntiOn sat (Set.Ici 0) ∧ sat 0=1 ∧
      (∀ x : ℝ, 0≤x → 0<sat x) ∧
      (∀ x : ℝ, x<1 → (x-1)*Real.exp (-x)<0) ∧
      (∀ x : ℝ, 1<x → 0<(x-1)*Real.exp (-x)) := by
  refine ⟨?_,by simp [sat],?_,?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · intro x hx; exact (slope x).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(slope x).deriv]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hx) (Real.exp_pos _)
  · intro x hx; unfold sat; positivity
  · intro x hx; exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (Real.exp_pos _)
  · intro x hx; exact mul_pos (sub_pos.mpr hx) (Real.exp_pos _)
#print axioms slope
#print axioms curvature
#print axioms normalized_shape
end PhysicsPilot.Range0251_0300.N0257
