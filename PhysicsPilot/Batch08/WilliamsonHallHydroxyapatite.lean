import Mathlib.Tactic
namespace PhysicsPilot.Batch08.WilliamsonHallHydroxyapatite
-- https://www.mdpi.com/2079-4991/10/9/1627 Eqs.9,10: conditional peak-broadening line.
theorem transform (k l L e s c beta : ℝ) (hL : L≠0) (hc : c≠0)
    (h : beta=k*l/(L*c)+4*e*s/c) : beta*c=k*l/L+4*e*s := by
  rw [h]
  field_simp
  ring
theorem identify (a e a' e' s t : ℝ) (hst : s≠t)
    (h1 : a+4*e*s=a'+4*e'*s) (h2 : a+4*e*t=a'+4*e'*t) :
    a=a' ∧ e=e' := by
  have he : (e-e')*(s-t)=0 := by nlinarith
  have h : e=e' := by
    rcases mul_eq_zero.mp he with h | h
    · linarith
    · exact False.elim (hst (sub_eq_zero.mp h))
  subst e'
  exact ⟨by linarith, rfl⟩
#print axioms transform
#print axioms identify
end PhysicsPilot.Batch08.WilliamsonHallHydroxyapatite
