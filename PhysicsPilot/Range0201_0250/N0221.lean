import Mathlib.Tactic
/-! Foods 5 (2016) 1 Eq4, M=K*(aw/(1-aw))^n; at fixed temperature
and formulation, complementary activities yield product K² and midpoint K.
Conditional isotherm, source finds other models empirically better. -/
namespace PhysicsPilot.Range0201_0250.N0221
noncomputable def moisture (K n a : ℝ) := K*(a/(1-a))^n
theorem reciprocal_activity (K n a : ℝ) (ha:0<a) (ha1:a<1) :
    moisture K n a * moisture K n (1-a)=K^2 ∧ moisture K n (1/2)=K := by
  have hb : 0<1-a := by linarith
  have hp : 0≤a/(1-a) := le_of_lt (div_pos ha hb)
  have hq : 0≤(1-a)/(1-(1-a)) := by
    rw [show 1-(1-a)=a by ring]; exact le_of_lt (div_pos hb ha)
  have hprod : a/(1-a)*((1-a)/(1-(1-a)))=1 := by
    rw [show 1-(1-a)=a by ring]
    field_simp [ne_of_gt ha,ne_of_gt hb]
  constructor
  · unfold moisture
    calc
      K*(a/(1-a))^n*(K*((1-a)/(1-(1-a)))^n) =
          K^2*((a/(1-a))^n*((1-a)/(1-(1-a)))^n) := by ring
      _ = K^2 := by rw [←Real.mul_rpow hp hq,hprod,Real.one_rpow,mul_one]
  · unfold moisture
    norm_num
#print axioms reciprocal_activity
end PhysicsPilot.Range0201_0250.N0221
