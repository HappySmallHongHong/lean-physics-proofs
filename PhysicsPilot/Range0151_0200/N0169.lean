import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! AAPT 2017 Q34 p8: plank 9.2m, box52kg, person71kg, isolated horizontal motion; after person walks to box displacement3.84m. Conservation of first mass moment, uniform plank. -/
namespace PhysicsPilot.Range0151_0200.N0169
theorem source (M : ℝ)
    (h : M*4.60+71*9.2 = 52*3.84+M*(4.60+3.84)+71*3.84) :
    M=2261/48 ∧ 47.1<M ∧ M<47.2 := by
  constructor
  · linarith
  · constructor <;> linarith
#print axioms source
end PhysicsPilot.Range0151_0200.N0169
