import Mathlib.Tactic
namespace PhysicsPilot.Batch08.MarkHouwinkRelativeViscosity
-- https://www.mdpi.com/2073-4360/16/20/2894 Eqs8,9; ratio of positive masses >1.
theorem sublinear_bounds (r a : ℝ) (hr : 1<r) (ha : 1/2<a) (hb : a<1) :
    Real.sqrt r < r^a ∧ r^a < r := by
  rw [Real.sqrt_eq_rpow]
  constructor
  · exact Real.rpow_lt_rpow_of_exponent_lt hr ha
  · simpa using Real.rpow_lt_rpow_of_exponent_lt hr hb
theorem ratio_measurements (K M1 M2 a eta1 eta2 : ℝ)
    (hK : 0<K) (h1 : 0<M1) (h2 : M1<M2)
    (ha : 1/2<a) (hb : a<1)
    (he1 : eta1=K*M1^a) (he2 : eta2=K*M2^a) :
    eta2/eta1=(M2/M1)^a ∧ Real.sqrt (M2/M1)<eta2/eta1 ∧ eta2/eta1<M2/M1 := by
  have hm : 0<M2 := by linarith
  have hrat : 1<M2/M1 := (lt_div_iff₀ h1).2 (by linarith)
  have he : eta2/eta1=(M2/M1)^a := by
    rw [he1, he2, Real.div_rpow (le_of_lt hm) (le_of_lt h1)]
    field_simp [ne_of_gt hK, ne_of_gt (Real.rpow_pos_of_pos h1 a)]
    ring
  rw [he]
  exact ⟨rfl, sublinear_bounds (M2/M1) a hrat ha hb⟩
#print axioms ratio_measurements
#print axioms sublinear_bounds
end PhysicsPilot.Batch08.MarkHouwinkRelativeViscosity
