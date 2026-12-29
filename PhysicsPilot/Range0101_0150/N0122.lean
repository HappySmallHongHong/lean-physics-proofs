import Mathlib.Tactic
/-! Gels 10 (2024) 243 Eq.(15),(16), polysaccharide hydrogels dye adsorption.
https://www.mdpi.com/2310-2861/10/4/243
Model q=Q*(K C)^n/(1+(K C)^n) for positive concentration, capacity and K. -/
namespace PhysicsPilot.Range0101_0150.N0122
noncomputable def uptake (Q K n C:ℝ) : ℝ := Q*(K*C)^n/(1+(K*C)^n)
theorem bounds (Q K n C:ℝ) (hQ:0<Q) (hK:0<K) (hC:0<C) :
    0<uptake Q K n C ∧ uptake Q K n C<Q := by
  have hp:0<(K*C)^n:=Real.rpow_pos_of_pos (by positivity) _
  unfold uptake
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    nlinarith
theorem odds_linear (Q K n C:ℝ) (hQ:0<Q) (hK:0<K) (hC:0<C) :
    Real.log (uptake Q K n C/(Q-uptake Q K n C))=n*(Real.log C+Real.log K) := by
  have hp:0<(K*C)^n:=Real.rpow_pos_of_pos (by positivity) _
  have h : uptake Q K n C/(Q-uptake Q K n C)=(K*C)^n := by
    have hn : Q-uptake Q K n C≠0 := ne_of_gt (sub_pos.mpr (bounds Q K n C hQ hK hC).2)
    apply (div_eq_iff hn).2
    unfold uptake
    field_simp; ring
  rw [h,Real.log_rpow (by positivity : 0<K*C),Real.log_mul (ne_of_gt hK) (ne_of_gt hC)]
  ring
#print axioms bounds
#print axioms odds_linear
end PhysicsPilot.Range0101_0150.N0122
