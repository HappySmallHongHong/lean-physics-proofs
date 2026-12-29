import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Temperature-adaptive rooftop covering with synergetic modulation of solar
and thermal radiation for maximal energy saving, iScience (2023), equations
(1)–(3),(9),(10), https://pmc.ncbi.nlm.nih.gov/articles/PMC10404751/
Adiabatic approximation: A I = ε σ (T^4−Tsky^4), absolute temperatures;
effective absorptance and emissivity are affine mixtures with open-area
fraction r. Prove unique nonnegative equilibrium and its cooling ordering
from the source mixture relation. Neglect underlying/convection heat exchange
exactly as in the specific equilibrium model, not a building prediction.
-/
namespace PhysicsPilot.Range0051_0100.N0061

noncomputable def mix (heat cool r : ℝ) := cool*r+heat*(1-r)
def Balanced (A ε I σ sky T : ℝ) : Prop := A*I=ε*σ*(T^4-sky^4)

theorem equilibrium_unique (A ε I σ sky : ℝ)
    (hA : 0≤A) (hε : 0<ε) (hI : 0≤I) (hσ : 0<σ) :
    ∃! T : ℝ, 0≤T ∧ Balanced A ε I σ sky T := by
  let X : ℝ := sky^4+A*I/(ε*σ)
  have hX : 0≤X := by dsimp [X]; positivity
  let T := Real.sqrt (Real.sqrt X)
  have hT : 0≤T := Real.sqrt_nonneg _
  have hT4 : T^4=X := by
    dsimp [T]
    rw [show (Real.sqrt (Real.sqrt X))^4=((Real.sqrt (Real.sqrt X))^2)^2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hX]
  refine ⟨T,⟨hT,?_⟩,?_⟩
  · unfold Balanced
    rw [hT4]
    dsimp [X]
    field_simp [ne_of_gt hε,ne_of_gt hσ]; ring
  · intro t ht
    have he : t^4=X := by
      have hb := ht.2
      unfold Balanced at hb
      dsimp [X]
      have H : t^4-sky^4=A*I/(ε*σ) := by
        apply (eq_div_iff (mul_ne_zero (ne_of_gt hε) (ne_of_gt hσ))).mpr
        linarith
      linarith
    exact (pow_left_inj₀ ht.1 hT (by decide : 4≠0)).mp (he.trans hT4.symm)

theorem mixture_cooling_order (Ah Ac eh ec I σ sky r₁ r₂ T₁ T₂ : ℝ)
    (heh : 0<eh) (hec : 0<ec) (hI : 0<I) (hσ : 0<σ)
    (hR₁ : 0≤r₁) (hR₂ : r₂≤1) (hr : r₁<r₂)
    (hopt : Ac*eh<Ah*ec) (ht₁ : 0≤T₁) (_ht₂ : 0≤T₂)
    (h1 : Balanced (mix Ah Ac r₁) (mix eh ec r₁) I σ sky T₁)
    (h2 : Balanced (mix Ah Ac r₂) (mix eh ec r₂) I σ sky T₂) :
    T₂<T₁ := by
  have he₁ : 0<mix eh ec r₁ := by
    unfold mix
    have h : 0<1-r₁ := by linarith
    positivity
  have he₂ : 0<mix eh ec r₂ := by
    unfold mix
    have h : 0<r₂ := by linarith
    have h' : 0≤1-r₂ := by linarith
    positivity
  have hcross : mix Ah Ac r₂*mix eh ec r₁ < mix Ah Ac r₁*mix eh ec r₂ := by
    have h := mul_pos (sub_pos.mpr hr) (sub_pos.mpr hopt)
    unfold mix
    nlinarith
  have hP₁ : T₁^4-sky^4=mix Ah Ac r₁*I/(mix eh ec r₁*σ) := by
    apply (eq_div_iff (mul_ne_zero (ne_of_gt he₁) (ne_of_gt hσ))).mpr
    unfold Balanced at h1
    linarith
  have hP₂ : T₂^4-sky^4=mix Ah Ac r₂*I/(mix eh ec r₂*σ) := by
    apply (eq_div_iff (mul_ne_zero (ne_of_gt he₂) (ne_of_gt hσ))).mpr
    unfold Balanced at h2
    linarith
  have hdiv : mix Ah Ac r₂*I/(mix eh ec r₂*σ) <
      mix Ah Ac r₁*I/(mix eh ec r₁*σ) := by
    apply (div_lt_div_iff₀ (mul_pos he₂ hσ) (mul_pos he₁ hσ)).mpr
    have H := mul_lt_mul_of_pos_right hcross (mul_pos hI hσ)
    convert H using 1 <;> ring
  rw [← hP₁,← hP₂] at hdiv
  by_contra! hn
  have H := pow_le_pow_left₀ ht₁ hn 4
  linarith

#print axioms equilibrium_unique
#print axioms mixture_cooling_order
end PhysicsPilot.Range0051_0100.N0061
