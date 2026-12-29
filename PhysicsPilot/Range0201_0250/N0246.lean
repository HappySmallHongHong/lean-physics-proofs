import Mathlib.Tactic
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2013.pdf#page=11
AAPT PhysicsBowl 2013 Q50 p11, solution p7. Abstract hydrostatic balance of ideal columns only, no real hazardous-material experiment. A_l y=A_r x volume conservation, m=ρ_w A_l h, ρ_w h=ρ(x+y) same depth pressure. -/
namespace PhysicsPilot.Range0201_0250.N0246
theorem unique_rise (Al Ar rho rw m h x y : ℝ)
    (ha:0<Al) (hb:0<Ar) (hr:0<rho)
    (hm : m=rw*Al*h) (hp : rw*h=rho*(x+y)) (hv : Al*y=Ar*x) :
    x=m/(rho*(Al+Ar)) := by
  have e : m=rho*(Al+Ar)*x := by
    calc
      m = Al*(rw*h) := by rw [hm]; ring
      _ = Al*(rho*(x+y)) := by rw [hp]
      _ = rho*(Al*x+Al*y) := by ring
      _ = rho*(Al*x+Ar*x) := by rw [hv]
      _ = rho*(Al+Ar)*x := by ring
  apply (eq_div_iff (ne_of_gt (mul_pos hr (add_pos ha hb)))).2
  linarith
theorem exam (x : ℝ) (h : x=(800:ℝ)/((68/5)*(13/2+15))) :
    273/100 < x ∧ x < 274/100 := by
  rw [h]; norm_num
#print axioms unique_rise
#print axioms exam
end PhysicsPilot.Range0201_0250.N0246
