import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! In Situ Evaluation of the Self-Heating Effect in Resistance Temperature
Sensors, Sensors 25 (2025) 3374, equations (1),(2).
https://www.mdpi.com/1424-8220/25/11/3374
Positive-temperature platinum resistance calibration R(T)=R0(1+AT+BT²)
with A>0, B<0. On the strictly increasing physical branch up to its
quadratic vertex we prove the paper's square-root inverse and injectivity.
Numerical source coefficients A=0.0039083 B=−0.0000005775 satisfy branch
monotonicity for the entire 0–850°C calibration interval.
-/
namespace PhysicsPilot.Range0051_0100.N0062

noncomputable def resistance (R₀ A B T : ℝ) := R₀*(1+A*T+B*T^2)
noncomputable def temperature (R₀ A B R : ℝ) :=
  (-A+Real.sqrt (A^2+4*B*(R/R₀-1)))/(2*B)

theorem calibration_inverse (R₀ A B T : ℝ)
    (hR : 0<R₀) (hB : B≠0) (hbranch : 0≤A+2*B*T) :
    temperature R₀ A B (resistance R₀ A B T)=T := by
  unfold temperature resistance
  have H : A^2+4*B*(R₀*(1+A*T+B*T^2)/R₀-1)=(A+2*B*T)^2 := by
    field_simp [ne_of_gt hR]; ring
  rw [H,Real.sqrt_sq hbranch]
  field_simp [hB]

theorem calibration_strict (R₀ A B T₁ T₂ : ℝ)
    (hR : 0<R₀) (hB : B<0) (hT : T₁<T₂) (hbranch : 0≤A+2*B*T₂) :
    resistance R₀ A B T₁ < resistance R₀ A B T₂ := by
  have hcoef : 0<A+B*(T₁+T₂) := by
    have H := mul_pos_of_neg_of_neg hB (show T₁-T₂<0 by linarith)
    nlinarith
  unfold resistance
  have H := mul_pos (sub_pos.mpr hT) hcoef
  apply mul_lt_mul_of_pos_left _ hR
  nlinarith

theorem standard_range_branch (T : ℝ) (hT : T≤850) :
    0≤(39083/10000000 : ℝ)+2*(-5775/10000000000)*T := by
  nlinarith

#print axioms calibration_inverse
#print axioms calibration_strict
#print axioms standard_range_branch
end PhysicsPilot.Range0051_0100.N0062
