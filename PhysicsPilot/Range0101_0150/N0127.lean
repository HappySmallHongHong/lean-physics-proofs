import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0127
-- AAPT 2019 Q16 p5: ideal jet falls 3.2m, g=10, 120 kg/min, no outgoing vertical momentum.
theorem jet_force (v F : ℝ) (hv : 0≤v) (h : v^2=2*10*(3.2:ℝ))
    (hF : F=(120/60)*v) : v=8 ∧ F=16 := by
  have hprod : (v-8)*(v+8)=0 := by nlinarith
  rcases mul_eq_zero.mp hprod with hz | hz <;> constructor <;> linarith
#print axioms jet_force
end PhysicsPilot.Range0101_0150.N0127
