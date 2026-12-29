import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Kosugi lognormal retention standardized argument; complementary error-function identity explicit conditional premise. -/
-- Primary source: https://acsess.onlinelibrary.wiley.com/doi/full/10.1002/saj2.70381
namespace PhysicsPilot.Range0351_0400.N0363
noncomputable section

def z (h m s : ℝ) := Real.log (h/m)/(Real.sqrt 2*s)
def sat (erfc : ℝ→ℝ) (h m s : ℝ) := erfc (z h m s)/2
theorem reciprocal_argument (h m s : ℝ) (hh : 0<h) (hm : 0<m) :
  z (m^2/h) m s = -z h m s := by
  unfold z
  have h : m^2/h/m=m/h := by field_simp [ne_of_gt hh,ne_of_gt hm]; ring
  rw [h,Real.log_div (ne_of_gt hm) (ne_of_gt hh),Real.log_div (ne_of_gt hh) (ne_of_gt hm)]
  ring
theorem argument_zero_iff (h m s : ℝ) (hh : 0<h) (hm : 0<m) (hs : 0<s) :
  z h m s=0 ↔ h=m := by
  have hd : 0<Real.sqrt 2*s := by positivity
  unfold z
  rw [div_eq_zero_iff,or_iff_left (ne_of_gt hd)]
  constructor
  · intro hlog
    have hdiv : h/m=1 := by
      rw [← Real.exp_log (div_pos hh hm),hlog,Real.exp_zero]
    exact (div_eq_iff (ne_of_gt hm)).mp hdiv |>.trans (one_mul m)
  · intro hEq
    rw [hEq,div_self (ne_of_gt hm),Real.log_one]
theorem complementary (erfc : ℝ→ℝ) (sym : ∀ x, erfc x+erfc (-x)=2) (h m s : ℝ) (hh : 0<h) (hm : 0<m) :
  sat erfc h m s+sat erfc (m^2/h) m s=1 := by
  unfold sat
  rw [reciprocal_argument h m s hh hm]
  linarith [sym (z h m s)]
theorem median (erfc : ℝ→ℝ) (sym : ∀ x, erfc x+erfc (-x)=2) (m s : ℝ) (hm : 0<m) : sat erfc m m s=1/2 := by
  have h := sym 0
  norm_num at h
  unfold sat z
  rw [div_self (ne_of_gt hm),Real.log_one,zero_div]
  linarith

end
#print axioms reciprocal_argument
#print axioms argument_zero_iff
#print axioms complementary
#print axioms median
end PhysicsPilot.Range0351_0400.N0363
