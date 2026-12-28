import Mathlib.Tactic
/-! Foods 10 (2021) 2519 Eqs3–4. Positive shear rates γ=x²,
positive root viscosity b, nonnegative root yield c. sqrtτ=c+b*x.
Two root-shear readings at x<y determine the coefficients. -/
namespace PhysicsBatch12.CassonChocolateCalibration
theorem fit (x y u v b c : ℝ) (_hx:0<x) (hxy:x<y)
    (hb:0<b) (_hc:0≤c)
    (hu:u=c+b*x) (hv:v=c+b*y) :
    b=(v-u)/(y-x) ∧ c=(u*y-v*x)/(y-x) ∧ u<v ∧
    u^2=c^2+2*c*b*x+b^2*x^2 := by
  have hd : y-x≠0 := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · apply (eq_div_iff hd).2
    rw [hu,hv]; ring
  · apply (eq_div_iff hd).2
    rw [hu,hv]; ring
  · rw [hu,hv]
    nlinarith [mul_pos hb (sub_pos.mpr hxy)]
  · rw [hu]; ring
#print axioms fit
end PhysicsBatch12.CassonChocolateCalibration
