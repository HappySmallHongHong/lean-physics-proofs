import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Buildings 11 (2021) 543 unnumbered Schroeder frequency and fourfold criterion. Positive reverberation time, room volume and frequency; approximate model, no acoustic certification. -/
namespace PhysicsBatch13.SchroederRoomThreshold

noncomputable def f (T V:ℝ) := 2000*Real.sqrt (T/V)
theorem fourfold_criterion_iff (T V F:ℝ) (hT:0<T) (hV:0<V) (hF:0<F) :
    4*f T V≤F ↔ T≤V*(F/8000)^2 := by
  have hs:0≤Real.sqrt (T/V) := Real.sqrt_nonneg _
  have he : (Real.sqrt (T/V))^2=T/V := Real.sq_sqrt (by positivity)
  unfold f
  constructor
  · intro h
    have h1 : Real.sqrt (T/V)≤F/8000 := by linarith
    have hm := mul_nonneg (sub_nonneg.mpr h1) (show 0≤F/8000+Real.sqrt (T/V) by positivity)
    have h2 : T/V≤(F/8000)^2 := by nlinarith
    have h3 := (div_le_iff₀ hV).mp h2
    nlinarith
  · intro h
    have h2 : T/V≤(F/8000)^2 := (div_le_iff₀ hV).mpr (by nlinarith)
    by_contra! hc
    have h3 : F/8000<Real.sqrt (T/V) := by linarith
    have hm := mul_pos (sub_pos.mpr h3) (show 0<Real.sqrt (T/V)+F/8000 by positivity)
    nlinarith
-- Joint model with Sabine T = 0.16 V/A; volume cancels at fixed total absorption area.
theorem sabine_absorption_threshold (T V A F:ℝ) (hT:0<T) (hV:0<V)
    (hA:0<A) (hF:0<F) (hSab:T*A=0.16*V) :
    4*f T V≤F ↔ 0.16*(8000:ℝ)^2/F^2≤A := by
  rw [fourfold_criterion_iff T V F hT hV hF]
  have hTform : T=0.16*V/A := (eq_div_iff hA.ne').mpr hSab
  rw [hTform,div_le_iff₀ hA,div_le_iff₀ (show 0<F^2 by positivity)]
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (show 0≤(8000:ℝ)^2 by norm_num)
    have h' : V*(0.16*(8000:ℝ)^2-A*F^2)≤0 := by nlinarith
    by_contra! hn
    have hpos : 0<V*(0.16*(8000:ℝ)^2-A*F^2) := mul_pos hV (sub_pos.mpr hn)
    linarith
  · intro h
    have hm := mul_le_mul_of_nonneg_left h hV.le
    nlinarith
#print axioms sabine_absorption_threshold
#print axioms fourfold_criterion_iff

end PhysicsBatch13.SchroederRoomThreshold
