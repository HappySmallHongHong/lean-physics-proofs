import Mathlib.Tactic
/-! Sensors 24 (2024) 6336 Eqs1–2. Normal-incidence fibre-sample
reflectance. Positive indices, reciprocal second branch. Lower-index
branch uses nonnegative square-root reflectance s=(nf-ns)/(nf+ns). -/
namespace PhysicsBatch12.FresnelFruitInverse
noncomputable def reflection (f n : ℝ) := ((n-f)/(n+f))^2
theorem reciprocal_ambiguity (f n : ℝ) (hf:0<f) (hn:0<n) (hne:n≠f) :
    reflection f (f^2/n)=reflection f n ∧ f^2/n≠n := by
  have hd : 0<n+f := by positivity
  have hd' : 0<f^2/n+f := by positivity
  constructor
  · unfold reflection
    field_simp [ne_of_gt hf,ne_of_gt hn,ne_of_gt hd,ne_of_gt hd']
    ring
  · intro h
    have hh := (div_eq_iff (ne_of_gt hn)).mp h
    have hfac : (f-n)*(f+n)=0 := by nlinarith
    exact hne ((sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by positivity))).symm)
theorem lower_branch (f n s : ℝ) (hf:0<f) (hn:0<n) (hlo:n≤f)
    (hs:s=(f-n)/(f+n)) :
    0≤s ∧ s<1 ∧ n=f*(1-s)/(1+s) ∧ s^2=reflection f n := by
  have hden : 0<f+n := by positivity
  have h0 : 0≤s := by rw [hs]; exact div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hden)
  have h1 : s<1 := by rw [hs]; exact (div_lt_iff₀ hden).mpr (by linarith)
  have hp := (eq_div_iff (ne_of_gt hden)).mp hs
  refine ⟨h0,h1,?_,?_⟩
  · apply (eq_div_iff (by linarith : 1+s≠0)).2
    nlinarith
  · unfold reflection
    rw [hs]
    field_simp [ne_of_gt hden,show n+f≠0 by positivity]
    ring
#print axioms reciprocal_ambiguity
#print axioms lower_branch
end PhysicsBatch12.FresnelFruitInverse
