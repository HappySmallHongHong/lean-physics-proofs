import Mathlib.Tactic
/-! AAPT PhysicsBowl 2022 Q44, p.9. Abstract first-order decay population with half-time 14.7 years, initial/final ratio 40. Positive ratio; no radiological handling advice.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=9 -/
namespace PhysicsPilot.Range0051_0100.N0094
theorem time (t:ℝ) (model:Real.exp (t/14.7*Real.log 2)=40) :
    t=14.7*Real.log 40/Real.log 2 ∧ 73.5<t ∧ t<88.2 := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have he := congrArg Real.log model
  rw [Real.log_exp] at he
  have ht : t=14.7*Real.log 40/Real.log 2 := by
    apply (eq_div_iff hl.ne').2
    linear_combination (14.7:ℝ)*he
  have h1 : Real.log ((2:ℝ)^5)<Real.log 40 := Real.log_lt_log (by positivity) (by norm_num)
  have h2 : Real.log 40<Real.log ((2:ℝ)^6) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1 h2
  norm_num at h1 h2
  refine ⟨ht,?_,?_⟩
  · rw [ht]
    apply (lt_div_iff₀ hl).2
    linarith
  · rw [ht]
    apply (div_lt_iff₀ hl).2
    linarith
#print axioms time
end PhysicsPilot.Range0051_0100.N0094
