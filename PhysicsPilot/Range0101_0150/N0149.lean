import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0149
-- AAPT 2018 Q28 p5. Down-positive, t after second object release at 2.10s.
-- Both test objects have ideal constant g=10, no air drag.
theorem relative_speed (t xRock xBall vRock vBall : ℝ)
    (hr : xRock=5*(t+2.1)^2) (hb : xBall=36*t+5*t^2)
    (hv1 : vRock=10*(t+2.1)) (hv2 : vBall=36+10*t)
    (hgap : xBall-xRock=28) : vBall-vRock=15 ∧ t=1001/300 := by
  constructor
  · linarith
  · nlinarith
#print axioms relative_speed
end PhysicsPilot.Range0101_0150.N0149
