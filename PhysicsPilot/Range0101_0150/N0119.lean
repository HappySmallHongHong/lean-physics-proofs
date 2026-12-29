import Mathlib.Tactic
/-! Foods 14 (2025) 767 Eq.(1), soy protein isolate composite hydrogel.
https://www.mdpi.com/2304-8158/14/5/767
Actual printed equation: η∞+(η0−η∞)/(1+λγ)^n (exponent outside bracket).
Positive λ,n and γ≥0, η0>η∞. No claim about alternative Cross laws. -/
namespace PhysicsPilot.Range0101_0150.N0119
noncomputable def viscosity (eta0 etai L n g : ℝ) : ℝ := etai+(eta0-etai)/(1+L*g)^n
theorem endpoints_and_bounds (eta0 etai L n g : ℝ) (heta:etai<eta0) (hL:0<L)
    (hn:0<n) (hg:0≤g) :
    viscosity eta0 etai L n 0=eta0 ∧ etai<viscosity eta0 etai L n g ∧
    viscosity eta0 etai L n g≤eta0 := by
  have hp:0<1+L*g := by positivity
  have h1:(1:ℝ)≤1+L*g := by nlinarith
  have hpow:0<(1+L*g)^n := Real.rpow_pos_of_pos hp _
  have hpow1:1≤(1+L*g)^n := by
    simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) h1 (le_of_lt hn)
  unfold viscosity
  refine ⟨by simp,?_,?_⟩
  · have h:0<(eta0-etai)/(1+L*g)^n := div_pos (sub_pos.mpr heta) hpow
    linarith
  · have h:(eta0-etai)/(1+L*g)^n≤eta0-etai := by
      apply (div_le_iff₀ hpow).2
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt heta)) (sub_nonneg.mpr hpow1)]
    linarith
theorem strict_shear_thinning (eta0 etai L n g h : ℝ) (heta:etai<eta0) (hL:0<L)
    (hn:0<n) (hg:0≤g) (hgh:g<h) :
    viscosity eta0 etai L n h<viscosity eta0 etai L n g := by
  have hp:0<1+L*g := by positivity
  have hq:1+L*g<1+L*h := by nlinarith [mul_pos hL (sub_pos.mpr hgh)]
  have hpow:=Real.rpow_lt_rpow (le_of_lt hp) hq hn
  unfold viscosity
  apply add_lt_add_left
  exact div_lt_div_of_pos_left (sub_pos.mpr heta) (Real.rpow_pos_of_pos hp n) hpow
#print axioms endpoints_and_bounds
#print axioms strict_shear_thinning
end PhysicsPilot.Range0101_0150.N0119
