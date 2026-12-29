import Mathlib.Tactic
/-! AAPT 2016 Q16 p4: initially at rest, quarter revolution in 1s, constant
angular acceleration, full revolution. Radians, nonnegative angular speed. -/
namespace PhysicsPilot.Range0151_0200.N0186
theorem full_turn (a w : ℝ) (hw : 0≤w)
    (hquarter : a/2=Real.pi/2) (hfull : w^2 = 2*a*(2*Real.pi)) :
    a=Real.pi ∧ w=2*Real.pi := by
  have ha : a=Real.pi := by linarith
  rw [ha] at hfull
  have hp := Real.pi_pos
  have hs : (w-2*Real.pi)*(w+2*Real.pi)=0 := by nlinarith
  rcases mul_eq_zero.mp hs with h|h
  · exact ⟨ha,by linarith⟩
  · linarith
theorem witness : (Real.pi:ℝ)/2=Real.pi/2 ∧ (2*Real.pi)^2=2*Real.pi*(2*Real.pi) := by constructor <;> ring
#print axioms full_turn
#print axioms witness
end PhysicsPilot.Range0151_0200.N0186
