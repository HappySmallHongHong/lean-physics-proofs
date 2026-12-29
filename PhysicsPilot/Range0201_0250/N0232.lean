import Mathlib.Tactic
/- AAPT 2014 Q15 p4, solution p1–2. Isolated collinear classroom collision
with 5kg object A and 10kg object B. Signed velocities initially +25 and −20,
A afterward −25 m/s. Infer B, exact dissipation and restitution. -/
namespace PhysicsPilot.Range0201_0250.N0232
theorem signed_collision (v Ki Kf e : ℝ)
    (hp : 5*25+10*(-20) = 5*(-25)+10*v)
    (hKi : Ki = (5*25^2+10*20^2)/2)
    (hKf : Kf = (5*25^2+10*v^2)/2)
    (hrest : e*(25+20)=v+25) :
    v=5 ∧ Ki-Kf=1875 ∧ 0<Kf ∧ Kf<Ki ∧ e=2/3 := by
  have hv : v=5 := by linarith
  subst v
  refine ⟨rfl,?_,?_,?_,?_⟩ <;> norm_num at * <;> linarith
#print axioms signed_collision
end PhysicsPilot.Range0201_0250.N0232
