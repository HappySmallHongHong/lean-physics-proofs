import Mathlib.Tactic
namespace PhysicsPilot.Batch09.VFTGlassShift
-- https://www.mdpi.com/1996-1944/19/13/2814 Eq1,2 parameter relation and
-- Eq6,11 quadratic vs rational approximation; natural log convention.
theorem parameter_conversion (B T Tg T0 : ℝ) (h1 : T-T0≠0) (h2 : Tg-T0≠0) :
    B/(T-T0)-B/(Tg-T0) =
      -(B/(Tg-T0))*(T-Tg)/(T-Tg+(Tg-T0)) := by
  rw [show T-Tg+(Tg-T0)=T-T0 by ring]
  field_simp
  ring
theorem approximation_error (A B d : ℝ) (hA : A≠0) (hd : 1-B/A*d≠0) :
    A*d/(1-B/A*d)-(A*d+B*d^2) = (B^2/A)*d^3/(1-B/A*d) := by
  apply (eq_div_iff hd).2
  rw [sub_mul,div_mul_cancel₀ _ hd]
  field_simp
  ring
#print axioms parameter_conversion
#print axioms approximation_error
end PhysicsPilot.Batch09.VFTGlassShift
