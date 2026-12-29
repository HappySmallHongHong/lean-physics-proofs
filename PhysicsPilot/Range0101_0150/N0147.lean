import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0147
-- AAPT 2018 Q17 p4: length20 cm, inner/outer radii1 and1.2 cm.
-- Include both lateral surfaces and BOTH annular end faces; p stands for pi.
theorem area (p A : ℝ) (h : A=2*p*1*20+2*p*1.2*20+2*p*(1.2^2-1^2)) :
    A=88.88*p := by linarith
theorem nearest (p A : ℝ) (hl : 3.141<p) (hu : p<3.142) (h : A=88.88*p) :
    278.5 < A ∧ A < 279.5 := by constructor <;> linarith
#print axioms area
#print axioms nearest
end PhysicsPilot.Range0101_0150.N0147
