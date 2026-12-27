import Mathlib.Tactic
namespace PhysicsPilot.Batch08.PB2019Q12
-- AAPT 2019 Q12 p4, radial spring extension d and radius 2d, ideal equilibrium.
theorem squared_omega (k m d w : ℝ) (hm : 0<m) (hd : 0<d)
    (h : k*d=m*w^2*(2*d)) : w^2=k/(2*m) := by
  apply (eq_div_iff (by positivity : 2*m ≠ 0)).2
  apply mul_right_cancel₀ (ne_of_gt hd)
  nlinarith
#print axioms squared_omega
end PhysicsPilot.Batch08.PB2019Q12
