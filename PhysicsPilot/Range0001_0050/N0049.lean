import Mathlib.Tactic
/-! AAPT PhysicsBowl 2024 Q25, p.6. Ideal Atwood machine, light inextensible
string and frictionless massless pulley (same tension on both sides as official model).
SI masses kg, gravity 10 m/s², tension N; heavier mass descending, lighter ascending.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=6 -/
namespace PhysicsPilot.Range0001_0050.N0049
theorem ideal (m₁ m₂ g T a:ℝ) (h₁:0<m₁) (h₂:0<m₂)
    (he₁:T-m₁*g=m₁*a) (he₂:m₂*g-T=m₂*a) :
    a=(m₂-m₁)*g/(m₁+m₂) ∧ T=2*m₁*m₂*g/(m₁+m₂) := by
  have hn:m₁+m₂≠0 := by positivity
  constructor
  · apply (eq_div_iff hn).2
    nlinarith
  · apply (eq_div_iff hn).2
    have h1:=congrArg (fun t:ℝ=>m₂*t) he₁
    have h2:=congrArg (fun t:ℝ=>m₁*t) he₂
    nlinarith
theorem answer (T a:ℝ) (h1:T-5*10=5*a) (h2:7*10-T=7*a) :
    a=5/3 ∧ T=175/3 ∧ 58.3<T ∧ T<58.4 := by
  have ha:a=5/3 := by linarith
  have ht:T=175/3 := by linarith
  exact ⟨ha,ht,by linarith,by linarith⟩
#print axioms ideal
#print axioms answer
end PhysicsPilot.Range0001_0050.N0049
