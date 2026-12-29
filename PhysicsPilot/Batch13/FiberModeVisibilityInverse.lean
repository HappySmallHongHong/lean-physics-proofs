import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Sensors 13 (2013) 2349 Eq3, positive mode intensity ratio k and dimensionless passive fringe visibility. No instrument design. -/
namespace PhysicsBatch13.FiberModeVisibilityInverse

noncomputable def V (k:ℝ) := 2*Real.sqrt k/(1+k)
theorem squared_defect (k:ℝ) (hk:0<k) :
    1-(V k)^2 = (1-k)^2/(1+k)^2 := by
  unfold V
  field_simp [show 1+k≠0 by positivity]
  nlinarith [Real.sq_sqrt hk.le]
theorem perfect_visibility (k:ℝ) (hk:0<k) :
    V k≤1 ∧ (V k=1 ↔ k=1) := by
  have hV : 0<V k := by unfold V; positivity
  have h := squared_defect k hk
  have hn : 0≤(1-k)^2/(1+k)^2 := by positivity
  refine ⟨?_,?_⟩
  · by_contra! hc
    nlinarith [mul_pos (sub_pos.mpr hc) (show 0<1+V k by positivity)]
  · constructor
    · intro he
      rw [he] at h
      have hz : (1-k)^2=0 := by
        have h0 : (1-k)^2/(1+k)^2=0 := by linarith
        exact (div_eq_zero_iff.mp h0).resolve_right (by positivity)
      nlinarith
    · intro he
      rw [he]
      norm_num [V]
theorem square_visibility (k:ℝ) (hk:0<k) :
    V k^2=4*k/(1+k)^2 := by
  unfold V
  field_simp [show 1+k≠0 by positivity]
  nlinarith [Real.sq_sqrt hk.le]
theorem same_visibility (k l:ℝ) (hk:0<k) (hl:0<l) :
    V k=V l ↔ k=l ∨ k*l=1 := by
  have h1 := square_visibility k hk
  have h2 := square_visibility l hl
  have hnk:1+k≠0 := by positivity
  have hnl:1+l≠0 := by positivity
  constructor
  · intro h
    have he : 4*k/(1+k)^2=4*l/(1+l)^2 := by rw [←h1,←h2,h]
    field_simp [hnk,hnl] at he
    have hh:(k-l)*(1-k*l)=0 := by nlinarith only [he]
    rcases mul_eq_zero.mp hh with h | h
    · left; linarith
    · right; linarith
  · rintro (h|h)
    · rw [h]
    · have hh:(k-l)*(1-k*l)=0 := by rw [h]; ring
      have he : 4*k/(1+k)^2=4*l/(1+l)^2 := by
        field_simp [hnk,hnl]
        nlinarith only [hh]
      have hs : V k^2=V l^2 := h1.trans (he.trans h2.symm)
      have hvk:0<V k := by unfold V; positivity
      have hvl:0<V l := by unfold V; positivity
      have hp:(V k-V l)*(V k+V l)=0 := by nlinarith
      have hsum:V k+V l≠0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hsum)
#print axioms same_visibility
#print axioms square_visibility
#print axioms squared_defect
#print axioms perfect_visibility

end PhysicsBatch13.FiberModeVisibilityInverse
