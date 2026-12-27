import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Water 10 (2018) 722 Eq (1), greenhouse substrates, fixed positive van Genuchten shape/scales with suction magnitude h≥0. Strict retention decrease, saturation endpoint and positive retention above residual water; not coupled Richards equation or measured efficacy. https://www.mdpi.com/2073-4441/10/6/722 -/
namespace PhysicsBatch06.VanGenuchtenRetention
noncomputable def θ (θr θs α n m h:ℝ):ℝ := (θs-θr)*(1/(1+(α*h)^n))^m+θr
theorem saturation (θr θs α n m:ℝ) (hn:0<n) :
    θ θr θs α n m 0=θs := by
  simp [θ,Real.zero_rpow hn.ne']
theorem strict_suction (θr θs α n m h₁ h₂:ℝ) (hθ:θr<θs) (hα:0<α)
    (hn:0<n) (hm:0<m) (hh₁:0≤h₁) (hh:h₁<h₂) :
    θ θr θs α n m h₂<θ θr θs α n m h₁ := by
  have hp₁:0≤α*h₁ := mul_nonneg hα.le hh₁
  have hp:α*h₁<α*h₂ := mul_lt_mul_of_pos_left hh hα
  have hp₂:0≤α*h₂ := le_of_lt (lt_of_le_of_lt hp₁ hp)
  have hpow:=Real.rpow_lt_rpow hp₁ hp hn
  have hD₁:0<1+(α*h₁)^n := by positivity
  have hD₂:0<1+(α*h₂)^n := by positivity
  have hrec:1/(1+(α*h₂)^n)<1/(1+(α*h₁)^n) := (div_lt_div_iff₀ hD₂ hD₁).2 (by linarith)
  have hrp:=Real.rpow_lt_rpow (show 0≤1/(1+(α*h₂)^n) by positivity) hrec hm
  unfold θ
  exact add_lt_add_right (mul_lt_mul_of_pos_left hrp (sub_pos.mpr hθ)) _
theorem residual_bound (θr θs α n m h:ℝ) (hθ:θr<θs) (hα:0<α) (hh:0≤h) :
    θr<θ θr θs α n m h := by
  have hd : 0<1+(α*h)^n := by positivity
  have hp : 0<(1/(1+(α*h)^n))^m := Real.rpow_pos_of_pos (by positivity) _
  have hp' := mul_pos (sub_pos.mpr hθ) hp
  unfold θ
  linarith
#print axioms saturation
#print axioms strict_suction
#print axioms residual_bound
end PhysicsBatch06.VanGenuchtenRetention
