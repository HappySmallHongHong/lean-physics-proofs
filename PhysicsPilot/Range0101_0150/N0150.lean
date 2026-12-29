import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0150
-- AAPT 2018 Q29 p5: virtual upright convex mirror image, di=-14.2 cm,
-- magnification 7.6/8.6. Ideal paraxial signed mirror law.
theorem focal (d f : ℝ) (hmag : 7.6*d=14.2*8.6)
    (hmirror : f*(d-14.2)=d*(-14.2)) :
    -123<f ∧ f< -121 := by
  have hd : d=3053/190 := by linarith
  rw [hd] at hmirror
  constructor <;> linarith
#print axioms focal
end PhysicsPilot.Range0101_0150.N0150
