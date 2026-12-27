import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Buildings 16 (2026) 749 Eqs (1),(2). Diffuse-field reverberation estimate with average absorption 0<a<1. Comparison normalized to same positive coefficient separately from exact threshold for differing coefficients 0.160/0.161 with positive V representing the common volume/surface-area ratio Vroom/Sroom; no experimental accuracy assertion. https://www.mdpi.com/2075-5309/16/4/749 -/
namespace PhysicsBatch06.EyringSabineComparison
noncomputable def E (k a:ℝ):ℝ := k/(-Real.log (1-a))
noncomputable def S (k a:ℝ):ℝ := k/a
theorem effective_absorption (a:ℝ) (ha:0<a) (ha':a<1) : a< -Real.log (1-a) := by
  have h:=Real.log_lt_sub_one_of_pos (show 0<1-a by linarith) (show 1-a≠1 by linarith)
  linarith
theorem same_prefactor (k a:ℝ) (hk:0<k) (ha:0<a) (ha':a<1) : E k a<S k a := by
  have h:=effective_absorption a ha ha'
  unfold E S
  apply (div_lt_div_iff₀ (show 0< -Real.log (1-a) by linarith) ha).2
  exact mul_lt_mul_of_pos_left h hk
theorem differing_constants (V a:ℝ) (hV:0<V) (ha:0<a) (ha':a<1) :
    E (0.161*V) a<S (0.16*V) a ↔ 161*a/160< -Real.log (1-a) := by
  have h:=effective_absorption a ha ha'
  unfold E S
  rw [div_lt_div_iff₀ (show 0< -Real.log (1-a) by linarith) ha]
  constructor
  · intro hh
    by_contra! hn
    have hp:=mul_le_mul_of_nonneg_right hn hV.le
    nlinarith
  · intro hh
    have hp:=mul_lt_mul_of_pos_right hh hV
    nlinarith
#print axioms effective_absorption
#print axioms same_prefactor
#print axioms differing_constants
end PhysicsBatch06.EyringSabineComparison
