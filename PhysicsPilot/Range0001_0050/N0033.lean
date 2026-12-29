import Mathlib.Tactic
/-! AAPT PhysicsBowl 2025 Q12 p.4. Ideal equal-mass head-on elastic collision at
pendulum lower point; initial signed velocity u>0, incoming bob and stationary
second bob. Momentum and kinetic energy together permit only exchange or
no velocity change; actual collision/separation branch excludes no exchange.
The initial pendulum then has zero kinetic energy and zero rise in the
ideal potential-energy model. Not a general collision-force law.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=4 -/
namespace PhysicsPilot.Range0001_0050.N0033
theorem exchange (u x y : ℝ) (hp : x+y=u) (he : x^2+y^2=u^2) :
    (x=u ∧ y=0) ∨ (x=0 ∧ y=u) := by
  have hh : (x+y)^2=u^2 := congrArg (fun t : ℝ => t^2) hp
  have h : x*y=0 := by nlinarith only [hh,he]
  rcases mul_eq_zero.mp h with hx|hy
  · right; exact ⟨hx,by linarith⟩
  · left; exact ⟨by linarith,hy⟩
theorem source (u x y g h : ℝ) (_hu : 0<u) (hg : 0<g)
    (hp : x+y=u) (he : x^2+y^2=u^2) (hcollision : y≠0) (hrise : 2*g*h=x^2) :
    x=0 ∧ h=0 := by
  have hx : x=0 := by
    rcases exchange u x y hp he with hh|hh
    · exact False.elim (hcollision hh.2)
    · exact hh.1
  refine ⟨hx,?_⟩
  rw [hx] at hrise
  exact (mul_eq_zero.mp (show (2*g)*h=0 by simpa using hrise)).resolve_left (by positivity)
theorem sourceAngle (u x y g h L angle : ℝ) (hu : 0<u) (hg : 0<g) (hL : 0<L)
    (hp : x+y=u) (he : x^2+y^2=u^2) (hcollision : y≠0) (hrise : 2*g*h=x^2)
    (hangle : h=L*(1-Real.cos angle)) (ha : 0≤angle) (ha' : angle≤Real.pi) :
    x=0 ∧ angle=0 := by
  have hs := source u x y g h hu hg hp he hcollision hrise
  refine ⟨hs.1,?_⟩
  have hc : 1-Real.cos angle=0 := by
    apply (mul_eq_zero.mp (show L*(1-Real.cos angle)=0 by rw [←hangle,hs.2])).resolve_left hL.ne'
  by_contra hn
  have hp' : 0<angle := lt_of_le_of_ne ha (Ne.symm hn)
  have ht := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) ha' hp'
  rw [Real.cos_zero] at ht
  linarith
#print axioms sourceAngle
#print axioms exchange
#print axioms source
end PhysicsPilot.Range0001_0050.N0033
