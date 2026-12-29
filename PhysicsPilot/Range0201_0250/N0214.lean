import Mathlib.Tactic
/-! AAPT 2015 Q48 p11. Two concentric conducting shells at electrostatic
equilibrium, radii a,2a,3a, common outer boundary potential kQ/(3a).
Inner potential zero; prescribed Gauss-law potential difference. -/
namespace PhysicsPilot.Range0201_0250.N0214
theorem charge_split (a k Q Qi Qo : ℝ) (ha:0<a) (hk:0<k)
    (hv:k*Qi/a-k*Qi/(2*a)= -k*Q/(3*a)) (ht:Qi+Qo=Q) :
    Qi= -(2/3)*Q ∧ Qo=(5/3)*Q := by
  field_simp [ne_of_gt ha] at hv
  have h : (k*a)*(3*Qi+2*Q)=0 := by nlinarith
  have hh := (mul_eq_zero.mp h).resolve_left (ne_of_gt (mul_pos hk ha))
  constructor <;> linarith
#print axioms charge_split
end PhysicsPilot.Range0201_0250.N0214
