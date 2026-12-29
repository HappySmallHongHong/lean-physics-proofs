import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/- Source: https://www.mdpi.com/2673-4109/4/3/51
CivilEng 4(3)51 Eq2 and https://www.mdpi.com/2073-4395/11/1/180, Kostiakov–Lewis empirical cumulative soil infiltration Z=A*t^B+f*t; 0<B<1, t>0, A>0, f≥0. Shape properties only, not field operating guidance. -/
namespace PhysicsPilot.Range0251_0300.N0278
noncomputable def amount (A B f t : ℝ) := A*t^B+f*t
noncomputable def rate (A B f t : ℝ) := A*B*t^(B-1)+f
theorem derivative (A B f t : ℝ) (ht:0<t) : HasDerivAt (amount A B f) (rate A B f t) t := by
  have h := (hasDerivAt_id t).rpow_const (Or.inl ht.ne') (p:=B)
  have h1 := (h.const_mul A).add ((hasDerivAt_id t).const_mul f)
  convert h1 using 1
  simp [rate,mul_assoc]
theorem rate_above_baseline (A B f t : ℝ) (hA:0<A) (hB:0<B) (ht:0<t) : f<rate A B f t := by
  unfold rate
  have h : 0<A*B*t^(B-1) := by positivity
  linarith
theorem declining_rate (A B f s t : ℝ) (hA:0<A) (hB:0<B) (hB1:B<1) (hs:0<s) (hst:s<t) :
    rate A B f t<rate A B f s := by
  unfold rate
  exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hs hst (sub_neg.mpr hB1)) (mul_pos hA hB)) f
#print axioms derivative
#print axioms rate_above_baseline
#print axioms declining_rate
end PhysicsPilot.Range0251_0300.N0278
