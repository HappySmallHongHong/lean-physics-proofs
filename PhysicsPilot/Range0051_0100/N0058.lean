import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Scaling microfluidic throughput with flow-balanced manifolds to simply
control devices with multiple inlets and outlets, Biomicrofluidics (2022),
equations (1)–(3), https://pmc.ncbi.nlm.nih.gov/articles/PMC9118023/
High-aspect-ratio rectangular channels, common fixed positive height and
viscosity. The source's resistance equation gives a necessary and sufficient
matching-width rule, and entails equal flow under equal pressure drop.
-/
namespace PhysicsPilot.Range0051_0100.N0058

noncomputable def resistance (μ h L w : ℝ) :=
  1/(1-(63/100)*(h/w)) * (12*μ*L/(h^3*w))

theorem resistance_reduced (μ h L w : ℝ) (hh : 0<h) (hw : h<w) :
    resistance μ h L w = 12*μ*L/(h^3*(w-(63/100)*h)) := by
  have hw0 : 0<w := lt_trans hh hw
  have hdiff : 0<w-(63/100)*h := by linarith
  have hterm : 1-(63/100)*(h/w)=(w-(63/100)*h)/w := by
    field_simp [ne_of_gt hw0]; ring
  unfold resistance
  rw [hterm,one_div_div,div_mul_div_comm]
  have hn1 : (w-(63/100)*h)*(h^3*w)≠0 := by positivity
  have hn2 : h^3*(w-(63/100)*h)≠0 := by positivity
  apply (div_eq_div_iff hn1 hn2).mpr
  ring

theorem balanced_width_iff (μ h L₁ L₂ w₁ w₂ : ℝ)
    (hμ : 0<μ) (hh : 0<h) (_hL₁ : 0<L₁) (hL₂ : 0<L₂)
    (hw₁ : h<w₁) (hw₂ : h<w₂) :
    resistance μ h L₁ w₁ = resistance μ h L₂ w₂ ↔
      w₁ = (63/100)*h*(1-L₁/L₂)+w₂*(L₁/L₂) := by
  have h1 : 0<w₁-(63/100)*h := by linarith
  have h2 : 0<w₂-(63/100)*h := by linarith
  rw [resistance_reduced _ _ _ _ hh hw₁,resistance_reduced _ _ _ _ hh hw₂]
  have hh3 : h^3≠0 := by positivity
  have hn1 : h^3*(w₁-(63/100)*h)≠0 := mul_ne_zero hh3 (ne_of_gt h1)
  have hn2 : h^3*(w₂-(63/100)*h)≠0 := mul_ne_zero hh3 (ne_of_gt h2)
  rw [div_eq_div_iff hn1 hn2]
  have Hrew : (63/100)*h*(1-L₁/L₂)+w₂*(L₁/L₂)=
      ((63/100)*h*(L₂-L₁)+w₂*L₁)/L₂ := by field_simp [ne_of_gt hL₂]; ring
  rw [Hrew,eq_div_iff (ne_of_gt hL₂)]
  constructor
  · intro H
    apply mul_left_cancel₀ (show 12*μ*h^3≠0 by positivity)
    linear_combination -H
  · intro H
    linear_combination -(12*μ*h^3)*H

theorem balanced_flow (μ h L₁ L₂ w₁ w₂ Q₁ Q₂ ΔP : ℝ)
    (hμ : 0<μ) (hh : 0<h) (hL₁ : 0<L₁) (hL₂ : 0<L₂)
    (hw₁ : h<w₁) (hw₂ : h<w₂)
    (hwidth : w₁=(63/100)*h*(1-L₁/L₂)+w₂*(L₁/L₂))
    (hP₁ : ΔP=resistance μ h L₁ w₁*Q₁)
    (hP₂ : ΔP=resistance μ h L₂ w₂*Q₂) :
    Q₁=Q₂ := by
  have hmatch := (balanced_width_iff μ h L₁ L₂ w₁ w₂ hμ hh hL₁ hL₂ hw₁ hw₂).mpr hwidth
  have hpos : 0<resistance μ h L₂ w₂ := by
    rw [resistance_reduced _ _ _ _ hh hw₂]
    have : 0<w₂-(63/100)*h := by linarith
    positivity
  rw [hmatch] at hP₁
  exact mul_left_cancel₀ (ne_of_gt hpos) (hP₁.symm.trans hP₂)

#print axioms resistance_reduced
#print axioms balanced_width_iff
#print axioms balanced_flow
end PhysicsPilot.Range0051_0100.N0058
