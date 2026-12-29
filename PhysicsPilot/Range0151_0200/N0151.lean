import Mathlib.Tactic
namespace PhysicsPilot.Range0151_0200.N0151
-- AAPT 2018 Q35 p6: 200 turns, square side0.18m, uniform perpendicular field
-- decreases 0.50T→0 over8s. Ideal Faraday average magnitude, not circuit design.
theorem emf (A E : ℝ) (hA : A=0.18^2) (he : 8*E=200*A*0.5) :
    A=0.0324 ∧ E=0.405 := by constructor <;> linarith
#print axioms emf
end PhysicsPilot.Range0151_0200.N0151
