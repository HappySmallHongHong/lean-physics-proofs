import Mathlib.Tactic

/-! AAPT PhysicsBowl 2025 Q28 solution p.2. The submerged fraction is invariant,
but the buoyant force changes for positive upward acceleration.
Ideal incompressible fluid in quasi-static equilibrium with effective gravitational accelerations
g and 11g/10. The Archimedes/weight balance equations are explicit assumptions.
https://aapt.org/Programs/PhysicsBowl/upload/PB25-Answers-solutions_v2.pdf#page=2 -/
namespace PhysicsPilot.Corrections.C0001

theorem correction (ρ V g mass q1 q2 B1 B2 : ℝ)
    (hρ : 0 < ρ) (hV : 0 < V) (hg : 0 < g) (hm : 0 < mass)
    (hb1 : B1 = ρ*V*q1*g) (hb2 : B2 = ρ*V*q2*(11*g/10))
    (he1 : B1 = mass*g) (he2 : B2 = mass*(11*g/10))
    (hhalf : q1 = 1/2) :
    q2 = 1/2 ∧ B2 = 11/10*B1 ∧ B1 < B2 := by
  have h1 : (ρ*V*q1-mass)*g = 0 := by linear_combination he1 - hb1
  have h2 : (ρ*V*q2-mass)*(11*g/10) = 0 := by linear_combination he2 - hb2
  have h1' := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hg)
  have h2' := (mul_eq_zero.mp h2).resolve_right (by positivity)
  have h3 : (ρ*V)*(q2-q1) = 0 := by linear_combination h2' - h1'
  have hz := (mul_eq_zero.mp h3).resolve_left (ne_of_gt (mul_pos hρ hV))
  have hp : 0 < B1 := by rw [he1]; positivity
  refine ⟨by linarith, ?_,?_⟩
  · linear_combination he2 - (11/10:ℝ)*he1
  · nlinarith [show (0:ℝ)<mass*g by positivity]

#print axioms correction
end PhysicsPilot.Corrections.C0001
