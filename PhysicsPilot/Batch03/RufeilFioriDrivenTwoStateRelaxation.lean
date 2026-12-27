import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
/-! E. Rufeil Fiori, C. Maes, Phys. Rev. E 110 024121 (2024),
doi:10.1103/PhysRevE.110.024121, arXiv:2404.19426, §III.B Eqs.(III.9),(III.10).
https://arxiv.org/pdf/2404.19426#page=7
Classical two-state Markov rate model, arbitrary time-dependent beta and energy gap.
Normalize the bounded rates, prove the simplified master equation and exact
exponential loss of initial-condition dependence. No empirical calorimetry claim. -/
namespace PhysicsBatch03.RufeilFioriDrivenTwoStateRelaxation
noncomputable def up (x:ℝ) : ℝ := Real.exp (-x)/(2*Real.cosh x)
noncomputable def down (x:ℝ) : ℝ := Real.exp x/(2*Real.cosh x)
theorem rate_normalization (x:ℝ) :
    up x+down x=1 ∧ 0<up x ∧ up x<1 ∧ 0<down x ∧ down x<1 := by
  have hden : 0<2*Real.cosh x := by exact mul_pos (by norm_num) (Real.cosh_pos x)
  have hu : 0<up x := div_pos (Real.exp_pos _) hden
  have hd : 0<down x := div_pos (Real.exp_pos _) hden
  have hs : up x+down x=1 := by
    unfold up down
    rw [←add_div,Real.cosh_eq]
    have h : 0<Real.exp x+Real.exp (-x) := add_pos (Real.exp_pos _) (Real.exp_pos _)
    field_simp
    ring
  exact ⟨hs,hu,by linarith,hd,by linarith⟩
theorem simplified_master (x p:ℝ) :
    up x*(1-p)-down x*p=up x-p := by
  have h := (rate_normalization x).1
  rw [show down x=1-up x by linarith]; ring
theorem relaxation (x p q : ℝ→ℝ)
    (hp : ∀ t, HasDerivAt p (up (x t)*(1-p t)-down (x t)*p t) t)
    (hq : ∀ t, HasDerivAt q (up (x t)*(1-q t)-down (x t)*q t) t)
    (t : ℝ) :
    p t-q t=Real.exp (-t)*(p 0-q 0) := by
  let g : ℝ→ℝ := fun s=>Real.exp s*(p s-q s)
  have hg (s:ℝ) : HasDerivAt g 0 s := by
    have hp' := hp s
    have hq' := hq s
    rw [simplified_master] at hp' hq'
    have h := (Real.hasDerivAt_exp s).mul (hp'.sub hq')
    convert h using 1
    ring
  have hmono : Monotone g := monotone_of_hasDerivAt_nonneg hg (fun _=>le_rfl)
  have hanti : Antitone g := antitone_of_hasDerivAt_nonpos hg (fun _=>le_rfl)
  have heq : g t=g 0 := by
    rcases le_total t 0 with h|h
    · exact le_antisymm (hmono h) (hanti h)
    · exact le_antisymm (hanti h) (hmono h)
  dsimp [g] at heq
  rw [Real.exp_zero,one_mul] at heq
  rw [Real.exp_neg]
  apply (eq_inv_mul_iff_mul_eq₀ (Real.exp_pos t).ne').2
  exact heq
theorem absolute_relaxation (x p q : ℝ→ℝ)
    (hp : ∀ t, HasDerivAt p (up (x t)*(1-p t)-down (x t)*p t) t)
    (hq : ∀ t, HasDerivAt q (up (x t)*(1-q t)-down (x t)*q t) t)
    (t : ℝ) :
    |p t-q t|=Real.exp (-t)*|p 0-q 0| := by
  rw [relaxation x p q hp hq t,abs_mul,abs_of_pos (Real.exp_pos _)]
#print axioms rate_normalization
#print axioms simplified_master
#print axioms relaxation
#print axioms absolute_relaxation
end PhysicsBatch03.RufeilFioriDrivenTwoStateRelaxation
