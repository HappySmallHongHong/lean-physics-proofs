import Mathlib.Tactic
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2013.pdf#page=9
AAPT PhysicsBowl 2013 Q38, p9, official solution p4–5. Ideal equal-resistance lamps; node voltages satisfy KCL after multiplication by R. Source circuit diagram interpreted at common nodes, no wiring advice. -/
namespace PhysicsPilot.Range0201_0250.N0245
theorem node_voltages (E c d x y : ℝ) (_hE : 0<E)
    (hC : E-c=c+(c-d)) (hD : c-d=d)
    (hX : E-x=x+(x-y)) (hY : x-y=2*y) :
    c=2*E/5 ∧ d=E/5 ∧ x=3*E/8 ∧ y=E/8 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
theorem brightness (E R c d x y : ℝ) (hE : 0<E) (hR : 0<R)
    (hC : E-c=c+(c-d)) (hD : c-d=d)
    (hX : E-x=x+(x-y)) (hY : x-y=2*y) :
    (E-c)^2/R < (E-x)^2/R ∧ x^2/R < c^2/R ∧
    (c-d)^2/R < (x-y)^2/R ∧ y^2/R < d^2/R := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := node_voltages E c d x y hE hC hD hX hY
  have e2 : 0 < E^2 := sq_pos_of_pos hE
  repeat' constructor
  all_goals apply div_lt_div_of_pos_right _ hR
  all_goals nlinarith
theorem witness (E : ℝ) : ∃ c d x y : ℝ,
    E-c=c+(c-d) ∧ c-d=d ∧ E-x=x+(x-y) ∧ x-y=2*y := by
  refine ⟨2*E/5,E/5,3*E/8,E/8,?_,?_,?_,?_⟩ <;> ring
#print axioms node_voltages
#print axioms brightness
#print axioms witness
end PhysicsPilot.Range0201_0250.N0245
