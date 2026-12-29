import Mathlib.Tactic
/-! AAPT PhysicsBowl 2024 Q38, p.8. Positive u,a,t,
initial velocities 2u,u, accelerations a,2a, same origin,
uniform acceleration; at t>0 velocities equal. Signed displacement formulas
are ideal kinematic assumptions. Derive actual ratio d2:d1=4:5.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=8 -/
namespace PhysicsPilot.Range0051_0100.N0052
theorem answer (u a t d₁ d₂:ℝ) (hu:0<u) (ha:0<a) (ht:0<t)
    (hv:2*u+a*t=u+2*a*t)
    (h1:d₁=2*u*t+a*t^2/2) (h2:d₂=u*t+(2*a)*t^2/2) :
    t=u/a ∧ d₁=5*u*t/2 ∧ d₂=2*u*t ∧ d₂/d₁=4/5 := by
  have he:a*t=u := by linarith
  have ht' : t=u/a := by apply (eq_div_iff ha.ne').2; nlinarith
  have hh := congrArg (fun x:ℝ=>x*t) he
  have hd1:d₁=5*u*t/2 := by nlinarith
  have hd2:d₂=2*u*t := by nlinarith
  refine ⟨ht',hd1,hd2,?_⟩
  rw [hd1,hd2]
  field_simp
  ring
#print axioms answer
end PhysicsPilot.Range0051_0100.N0052
