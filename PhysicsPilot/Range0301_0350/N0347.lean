import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Ideal normalized collinear opposite point charges at 0 and 1; scalar potential versus signed field. -/
-- Primary source: https://aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2008_Exam.pdf#page=7
namespace PhysicsPilot.Range0301_0350.N0347
noncomputable section

def pot (x : ℝ) := 3/|x|-1/|x-1|
def fld (x : ℝ) := (if x<0 then -3/x^2 else 3/x^2)+(if x<1 then 1/(x-1)^2 else -1/(x-1)^2)
theorem no_left_potential (x : ℝ) (hx : x<0) : 0<pot x := by
  unfold pot
  rw [abs_of_neg hx,abs_of_neg (by linarith : x-1<0)]
  apply sub_pos.mpr
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
  linarith
theorem middle_potential (x : ℝ) (hx : 0<x) (hx1 : x<1) : pot x=0 ↔ x=3/4 := by
  unfold pot
  rw [abs_of_pos hx,abs_of_neg (by linarith : x-1<0),sub_eq_zero]
  rw [div_eq_div_iff (ne_of_gt hx) (by linarith : -(x-1)≠0)]
  constructor <;> intro h <;> linarith
theorem right_potential (x : ℝ) (hx : 1<x) : pot x=0 ↔ x=3/2 := by
  unfold pot
  rw [abs_of_pos (by linarith : 0<x),abs_of_pos (by linarith : 0<x-1),sub_eq_zero]
  rw [div_eq_div_iff (by linarith : x≠0) (by linarith : x-1≠0)]
  constructor <;> intro h <;> linarith
theorem no_left_field (x : ℝ) (hx : x<0) : fld x<0 := by
  unfold fld
  rw [if_pos hx,if_pos (by linarith : x<1)]
  have h : 1/(x-1)^2 < 3/x^2 := by
    apply (div_lt_div_iff₀ (sq_pos_of_ne_zero (by linarith : x-1≠0)) (sq_pos_of_ne_zero (ne_of_lt hx))).2
    nlinarith [sq_nonneg x]
  rw [neg_div]
  linarith
theorem no_middle_field (x : ℝ) (hx : 0<x) (hx1 : x<1) : 0<fld x := by
  unfold fld
  rw [if_neg (not_lt.mpr (le_of_lt hx)),if_pos hx1]
  positivity
theorem right_field (x : ℝ) (hx : 1<x) : fld x=0 ↔ x=(3+Real.sqrt 3)/2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hsp := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)
  have hs1 : 1<Real.sqrt 3 := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg 3) h]
  unfold fld
  rw [if_neg (by linarith : ¬x<0),if_neg (by linarith : ¬x<1),neg_div,← sub_eq_add_neg,sub_eq_zero]
  rw [div_eq_div_iff (pow_ne_zero 2 (by linarith : x≠0)) (pow_ne_zero 2 (by linarith : x-1≠0))]
  constructor
  · intro h
    have hp : (2*x-3-Real.sqrt 3)*(2*x-3+Real.sqrt 3)=0 := by nlinarith
    rcases mul_eq_zero.mp hp with h|h <;> linarith
  · intro h
    rw [h]
    nlinarith

end
#print axioms no_left_potential
#print axioms middle_potential
#print axioms right_potential
#print axioms no_left_field
#print axioms no_middle_field
#print axioms right_field
end PhysicsPilot.Range0301_0350.N0347
