import Mathlib.Tactic
/-! Ryu–Chung–Park, iScience 24 102934 (2021), arXiv:1810.11148 Supplemental §9 p20,
Eqs (14),(15). Treat generalized thermoelectric DoFs as fixed, as stated in approximation.
Let H=T'_h, C=T'_c, Z=Zgen, Δ=ΔT. All temperature quantities in kelvin; γ=load/internal resistance.
Optimize the resulting dimensionless rational efficiency, not the full varying-material model.
https://arxiv.org/pdf/1810.11148#page=20 -/
namespace PhysicsBatch02.RyuGeneralizedEfficiencyOptimum
noncomputable def s (Z H C : ℝ) := Real.sqrt (1+Z*(H+C)/2)
noncomputable def eta (Z H C D γ : ℝ) := Z*D*γ/(γ^2+(2+Z*H)*γ+(1+Z*(H+C)/2))

theorem optimum (Z H C D γ : ℝ) (hZ : 0<Z) (hH : 0<H) (hC : 0<C) (hD : 0<D)
    (hg : 0<γ) :
    eta Z H C D γ ≤ eta Z H C D (s Z H C) ∧
    (eta Z H C D γ=eta Z H C D (s Z H C) ↔ γ=s Z H C) := by
  have hc : 0<1+Z*(H+C)/2 := by positivity
  have hs : 0<s Z H C := Real.sqrt_pos.2 hc
  have hss : (s Z H C)^2=1+Z*(H+C)/2 := Real.sq_sqrt hc.le
  have hp : 0<γ^2+(2+Z*H)*γ+(1+Z*(H+C)/2) := by positivity
  have hq : 0<(s Z H C)^2+(2+Z*H)*(s Z H C)+(1+Z*(H+C)/2) := by positivity
  have hd : 0<Z*D*(s Z H C) := by positivity
  have he :
      Z*D*(s Z H C)*(γ^2+(2+Z*H)*γ+(1+Z*(H+C)/2))-
      Z*D*γ*((s Z H C)^2+(2+Z*H)*(s Z H C)+(1+Z*(H+C)/2))
      =Z*D*(s Z H C)*(γ-s Z H C)^2 := by
    linear_combination Z*D*(s Z H C-γ)*(-hss)
  unfold eta
  refine ⟨(div_le_div_iff₀ hp hq).mpr ?_,?_⟩
  · nlinarith [mul_nonneg hd.le (sq_nonneg (γ-s Z H C))]
  · constructor
    · intro h
      have heq := (div_eq_div_iff hp.ne' hq.ne').mp h
      have hzero : Z*D*(s Z H C)*(γ-s Z H C)^2=0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hd.ne'))
    · rintro rfl; rfl

theorem maximumValue (Z H C D : ℝ) (hZ : 0<Z) (hH : 0<H) (hC : 0<C) (_hD : 0<D) :
    eta Z H C D (s Z H C) = (D/H)*(s Z H C-1)/(s Z H C+C/H) := by
  have hc : 0<1+Z*(H+C)/2 := by positivity
  have hs : 0<s Z H C := Real.sqrt_pos.2 hc
  have hss : (s Z H C)^2=1+Z*(H+C)/2 := Real.sq_sqrt hc.le
  have hq : 0<(s Z H C)^2+(2+Z*H)*(s Z H C)+(1+Z*(H+C)/2) := by positivity
  have hden : 0<s Z H C+C/H := by positivity
  have hden' : 0<s Z H C*H+C := by positivity
  have hrewrite : (D/H)*(s Z H C-1)/(s Z H C+C/H) =
      D*(s Z H C-1)/(s Z H C*H+C) := by
    field_simp [hH.ne',hden.ne',hden'.ne']

  rw [hrewrite]
  unfold eta
  apply (div_eq_div_iff hq.ne' hden'.ne').2
  linear_combination (-D*(s Z H C+1))*hss
#print axioms optimum
#print axioms maximumValue
end PhysicsBatch02.RyuGeneralizedEfficiencyOptimum
