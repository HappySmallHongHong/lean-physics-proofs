import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0129
-- AAPT 2019 Q23 p6: block weight 30N, height 10m, final speed 7m/s, g10.
-- Explicitly assumes starts at rest and average resisting force acts opposite displacement.
theorem average_resistance (F : ℝ) (h : 30*10-F*10=(1/2)*(30/10)*7^2) : F=22.65 := by linarith
#print axioms average_resistance
end PhysicsPilot.Range0101_0150.N0129
