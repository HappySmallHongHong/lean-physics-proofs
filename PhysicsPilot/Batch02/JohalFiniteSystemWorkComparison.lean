import Mathlib.Tactic
/-! Johal, Phys Rev E 94 012123 (2016), Eq4–9/Table I pp4–7.
Reversible infinitesimal cycles and positive heat capacity assumed. D is entropy difference,
M is the mean temperature difference in energy divided by D; H,L temperatures in kelvin.
https://arxiv.org/pdf/1601.07035#page=6 -/
namespace PhysicsBatch02.JohalFiniteSystemWorkComparison
def Wplus (H M D : ℝ) : ℝ := (H-M)*D
def Wminus (L M D : ℝ) : ℝ := (M-L)*D
noncomputable def eplus (H M : ℝ) : ℝ := 1-M/H
noncomputable def eminus (L M : ℝ) : ℝ := 1-L/M

theorem workOrdering (H L M D : ℝ) (hD : 0<D) :
    Wplus H M D ≤ Wminus L M D ↔ (H+L)/2≤M := by
  unfold Wplus Wminus
  rw [mul_le_mul_right hD]
  constructor <;> intro h <;> linarith

theorem efficiencyOrdering (H L M : ℝ) (hH : 0<H) (hL : 0<L) (hM : 0<M) :
    eplus H M ≤ eminus L M ↔ Real.sqrt (H*L) ≤ M := by
  unfold eplus eminus
  have hh : 0≤H*L := by positivity
  have hs := Real.sq_sqrt hh
  have hsp := Real.sqrt_nonneg (H*L)
  constructor
  · intro h
    have h' : L/M ≤ M/H := by linarith
    have := (div_le_div_iff₀ hM hH).mp h'
    by_contra! hbad
    nlinarith [mul_pos (sub_pos.mpr hbad) (show 0<Real.sqrt (H*L)+M by positivity)]
  · intro h
    have hh' : L*H≤M*M := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤M+Real.sqrt (H*L) by positivity)]
    have h' : L/M≤M/H := (div_le_div_iff₀ hM hH).mpr hh'
    linarith
theorem regimes (H L M D : ℝ) (hH : 0<H) (hL : 0<L) (hlt : L<H)
    (hM : 0<M) (hD : 0<D) :
    ((H+L)/2≤M → Wplus H M D ≤ Wminus L M D ∧ eplus H M < eminus L M) ∧
    (Real.sqrt (H*L)<M ∧ M<(H+L)/2 → Wminus L M D < Wplus H M D ∧ eplus H M < eminus L M) ∧
    (M≤Real.sqrt (H*L) → Wminus L M D < Wplus H M D ∧ eminus L M ≤ eplus H M) := by
  have hs := Real.sq_sqrt (show 0≤H*L by positivity)
  have hp := Real.sqrt_nonneg (H*L)
  have ha : Real.sqrt (H*L)<(H+L)/2 := by
    by_contra! h
    nlinarith [sq_pos_of_ne_zero (show H-L≠0 by linarith),mul_nonneg (sub_nonneg.mpr h) (show 0≤Real.sqrt (H*L)+(H+L)/2 by positivity)]
  have eLt (h : Real.sqrt (H*L)<M) : eplus H M < eminus L M := by
    unfold eplus eminus
    have hh : L*H<M*M := by nlinarith [mul_pos (sub_pos.mpr h) (show 0<M+Real.sqrt (H*L) by positivity)]
    have hh' := (div_lt_div_iff₀ hM hH).2 hh
    linarith
  have wLt (h : M<(H+L)/2) : Wminus L M D<Wplus H M D :=
    lt_of_not_ge (fun hh => (not_le.mpr h) ((workOrdering H L M D hD).mp hh))
  refine ⟨fun h => ⟨(workOrdering H L M D hD).2 h,eLt (lt_of_lt_of_le ha h)⟩,fun h=>⟨wLt h.2,eLt h.1⟩,fun h=>⟨wLt (lt_of_le_of_lt h ha),?_⟩⟩
  unfold eplus eminus
  have hh : M*M ≤ L*H := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤Real.sqrt (H*L)+M by positivity)]
  have hh' := (div_le_div_iff₀ hH hM).2 hh
  linarith
#print axioms workOrdering
#print axioms efficiencyOrdering
#print axioms regimes
end PhysicsBatch02.JohalFiniteSystemWorkComparison
