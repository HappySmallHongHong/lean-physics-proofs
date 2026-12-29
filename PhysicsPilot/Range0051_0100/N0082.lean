import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Emerging Schemes for Advancing 2D Material Photoconductive-Type
Photodetectors (2023), specific detectivity, https://pmc.ncbi.nlm.nih.gov/articles/PMC10707280/
Shot-noise-limited evaluation, fixed responsivity and elementary charge:
area-normalized detectivity depends on dark current density, not device
area alone. We prove exact scaling and comparison only within this formula. -/
namespace PhysicsPilot.Range0051_0100.N0082
noncomputable def detectivity (R A e I : ℝ) :=
  R*Real.sqrt A/Real.sqrt (2*e*I)

theorem density_formula (R A e j : ℝ) (hA : 0<A) (he : 0<e) (hj : 0<j) :
    detectivity R A e (j*A)=R/Real.sqrt (2*e*j) := by
  unfold detectivity
  have H : 2*e*(j*A)=(2*e*j)*A := by ring
  rw [H,Real.sqrt_mul (by positivity : 0≤2*e*j)]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hA),ne_of_gt (Real.sqrt_pos.2 (by positivity : 0<2*e*j))]
  ring

theorem squared_formula (R A e I : ℝ) (hA : 0≤A) (he : 0<e) (hI : 0<I) :
    detectivity R A e I ^ 2=R^2*A/(2*e*I) := by
  unfold detectivity
  rw [div_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt (by positivity : 0≤2*e*I)]

theorem equal_area_scaling (R e j A₁ A₂ : ℝ) (he : 0<e) (hj : 0<j)
    (h₁ : 0<A₁) (h₂ : 0<A₂) :
    detectivity R A₁ e (j*A₁)=detectivity R A₂ e (j*A₂) := by
  rw [density_formula _ _ _ _ h₁ he hj,density_formula _ _ _ _ h₂ he hj]

theorem dark_density_penalty (R A e j₁ j₂ : ℝ) (hR : 0<R) (hA : 0<A)
    (he : 0<e) (h₁ : 0<j₁) (h : j₁<j₂) :
    detectivity R A e (j₂*A)<detectivity R A e (j₁*A) := by
  have h₂ : 0<j₂ := lt_trans h₁ h
  rw [density_formula _ _ _ _ hA he h₂,density_formula _ _ _ _ hA he h₁]
  apply div_lt_div_of_pos_left hR (Real.sqrt_pos.2 (by positivity))
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith [mul_pos he (sub_pos.mpr h)]

#print axioms density_formula
#print axioms squared_formula
#print axioms equal_area_scaling
#print axioms dark_density_penalty
end PhysicsPilot.Range0051_0100.N0082
