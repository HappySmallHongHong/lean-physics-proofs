import Mathlib.Tactic
/- Source: https://www.mdpi.com/2306-5338/4/3/40
Hydrology 4(3)40 EqA8 modified Turc model: fixed positive A=K2(23.89S+50), T>0, T/(T+15). Abstract empirical response not operational guidance; article finds low temporal correlation. -/
namespace PhysicsPilot.Range0251_0300.N0276
noncomputable def pet (A T : ℝ) := A*T/(T+15)
theorem fractional_bounds (A T : ℝ) (hA:0<A) (hT:0<T) : 0<pet A T ∧ pet A T<A := by
  unfold pet
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0<T+15)).2
    nlinarith
theorem exact_inverse (A T : ℝ) (hA:0<A) (hT:0<T) :
    T=15*pet A T/(A-pet A T) := by
  have hp := (fractional_bounds A T hA hT).2
  apply (eq_div_iff (sub_pos.mpr hp).ne').2
  unfold pet
  field_simp [show T+15≠0 by positivity]; ring
theorem increasing (A T U : ℝ) (hA:0<A) (hT:0<T) (hTU:T<U) : pet A T<pet A U := by
  unfold pet
  apply (div_lt_div_iff₀ (by positivity : 0<T+15) (by linarith : 0<U+15)).2
  nlinarith [mul_pos hA (sub_pos.mpr hTU)]
#print axioms fractional_bounds
#print axioms exact_inverse
#print axioms increasing
end PhysicsPilot.Range0251_0300.N0276
