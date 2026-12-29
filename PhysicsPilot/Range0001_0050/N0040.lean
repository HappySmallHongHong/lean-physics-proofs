import Mathlib.Tactic
/-! AAPT PhysicsBowl 2026 Q44 p.10, ideal small-amplitude pendulum and ideal
horizontal spring. Equal Earth period P, spring unaffected by gravity, pendulum
period scales inverse-square-root of g. Derive lunar factor 5/2 and frequency
comparison using exact squared period laws, with positive periods.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=10 -/
namespace PhysicsPilot.Range0001_0050.N0040
theorem factor (P Q : ℝ) (hP : 0<P) (hQ : 0<Q)
    (h : Q^2*1.6=P^2*10) : Q=(5/2)*P := by
  have hs : Q^2=((5/2)*P)^2 := by nlinarith
  have ht : (Q-(5/2)*P)*(Q+(5/2)*P)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (by positivity))
theorem source (P Q : ℝ) (hP : 0<P) (hQ : 0<Q)
    (h : Q^2*1.6=P^2*10) : P<Q ∧ 60/Q<60/P := by
  have hf := factor P Q hP hQ h
  have ht : P<Q := by linarith
  refine ⟨ht,(div_lt_div_iff₀ hQ hP).2 ?_⟩
  linarith
#print axioms factor
#print axioms source
end PhysicsPilot.Range0001_0050.N0040
