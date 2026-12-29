import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/2304-8158/10/8/1709
Foods 10(8)1709 Eq19 Burgers creep model, positive retardation amplitude B and rate k=G1/η1, linear viscous term. Exact finite-difference separates delayed exponential contribution; no material fabrication. -/
namespace PhysicsPilot.Range0251_0300.N0258
noncomputable def compliance (A B k C t : ℝ) := A+B*(1-Real.exp (-k*t))+C*t
theorem second_difference (A B k C t d : ℝ) :
    compliance A B k C (t+2*d)-2*compliance A B k C (t+d)+compliance A B k C t =
      -B*Real.exp (-k*t)*(1-Real.exp (-k*d))^2 := by
  unfold compliance
  rw [show -k*(t+2*d)=-k*t+(-k*d+ -k*d) by ring,
      show -k*(t+d)=-k*t+ -k*d by ring]
  repeat' rw [Real.exp_add]
  ring
theorem strict_decrease_in_increments (A B k C t d : ℝ) (hB:0<B) (hk:0<k) (hd:0<d) :
    compliance A B k C (t+2*d)-compliance A B k C (t+d) <
      compliance A B k C (t+d)-compliance A B k C t := by
  have he : Real.exp (-k*d)<1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hk hd])
  have hsq : 0<(1-Real.exp (-k*d))^2 := sq_pos_of_pos (sub_pos.mpr he)
  have hn : -B*Real.exp (-k*t)*(1-Real.exp (-k*d))^2<0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hB) (Real.exp_pos _)) hsq
  rw [← second_difference A B k C t d] at hn
  linarith
#print axioms second_difference
#print axioms strict_decrease_in_increments
end PhysicsPilot.Range0251_0300.N0258
