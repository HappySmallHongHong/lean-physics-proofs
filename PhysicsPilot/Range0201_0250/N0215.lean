import Mathlib.Tactic
/-! Chemosensors 9 (2021) 312, Eqs 2–4. Mature cement, one-dimensional
absorption; h=k√t, I=S√t, S/k=φ. Positive k and times, 0≤φ≤1. -/
namespace PhysicsPilot.Range0201_0250.N0215
theorem two_readings (k S phi t u : ℝ) (hk:0<k) (ht:0<t) (hu:0<u)
    (_hp:0≤phi) (hp1:phi≤1) (h:S/k=phi) :
    (S*Real.sqrt t)/(k*Real.sqrt t)=phi ∧
    (S*Real.sqrt u)/(k*Real.sqrt u)=phi ∧
    S*Real.sqrt t≤k*Real.sqrt t := by
  have ht' := Real.sqrt_pos.2 ht
  have hu' := Real.sqrt_pos.2 hu
  have hs : S=phi*k := (div_eq_iff (ne_of_gt hk)).mp h
  rw [hs]
  refine ⟨?_,?_,?_⟩
  · field_simp [ne_of_gt hk,ne_of_gt ht']; ring
  · field_simp [ne_of_gt hk,ne_of_gt hu']; ring
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (mul_nonneg (le_of_lt hk) (le_of_lt ht'))]
#print axioms two_readings
end PhysicsPilot.Range0201_0250.N0215
