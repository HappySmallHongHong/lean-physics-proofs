import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0148
-- AAPT 2018 Q20 p4: frictionless solid disk (7.07kg,0.66m) and 1.53kg falling mass.
-- Conditional on no slip and Newton/torque laws; g=10.
theorem solve (a alpha T : ℝ) (ha : a=0.66*alpha)
    (hF : 1.53*10-T=1.53*a)
    (hT : T*0.66=(1/2)*7.07*0.66^2*alpha) :
    4.57 < alpha ∧ alpha < 4.58 ∧ 10.67<T ∧ T<10.70 := by
  constructor
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩
#print axioms solve
end PhysicsPilot.Range0101_0150.N0148
