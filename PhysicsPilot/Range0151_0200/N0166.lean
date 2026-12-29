import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! AAPT 2017 Q20 p5. Ideal additive red/green/blue components, independent binary spectral reflectances; appearance green under cyan fixes only G and B, yellow illumination gives green or yellow. -/
namespace PhysicsPilot.Range0151_0200.N0166
def reflect (L R : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (L.1 && R.1,L.2.1 && R.2.1,L.2.2 && R.2.2)
theorem possible (R : Bool × Bool × Bool)
    (h : reflect (false,true,true) R=(false,true,false)) :
    reflect (true,true,false) R=(false,true,false) ∨
    reflect (true,true,false) R=(true,true,false) := by
  rcases R with ⟨r,g,b⟩
  cases r <;> cases g <;> cases b <;> simp [reflect] at *
theorem both_possible :
    (∃ R, reflect (false,true,true) R=(false,true,false) ∧
      reflect (true,true,false) R=(false,true,false)) ∧
    (∃ R, reflect (false,true,true) R=(false,true,false) ∧
      reflect (true,true,false) R=(true,true,false)) := by
  exact ⟨⟨(false,true,false),rfl,rfl⟩,⟨(true,true,false),rfl,rfl⟩⟩
#print axioms possible
#print axioms both_possible
end PhysicsPilot.Range0151_0200.N0166
