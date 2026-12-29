import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! A High-Efficiency Radio-Frequency-Assisted Hot-Air Drying Method for
the Production of Restructured Bitter Melon and Apple Chips (2024), Eq. 16,
https://pmc.ncbi.nlm.nih.gov/articles/PMC10814064/
Guggenheim–Anderson–de Boer food moisture isotherm; exact positivity and
strict increase on the positive denominator branch 0≤K*a<1. No experimental
claim outside the calibration humidity interval. -/
namespace PhysicsPilot.Range0051_0100.N0076
noncomputable def moisture (M C K a : ℝ) :=
    M*C*K*a/((1-K*a)*(1-K*a+C*K*a))

theorem den_pos (C K a : ℝ) (hC : 0<C) (hKa : 0≤K*a) (hx : K*a<1) :
    0<(1-K*a)*(1-K*a+C*K*a) := by
  have h : 0<1-K*a := by linarith
  have h' : 0≤C*(K*a) := mul_nonneg hC.le hKa
  apply mul_pos h
  nlinarith

theorem strict_moisture (M C K a b : ℝ) (hM : 0<M) (hC : 0<C)
    (hK : 0<K) (ha : 0≤a) (hab : a<b) (hb : K*b<1) :
    moisture M C K a<moisture M C K b := by
  have hx : 0≤K*a := mul_nonneg hK.le ha
  have hxy : K*a<K*b := mul_lt_mul_of_pos_left hab hK
  have hy : 0≤K*b := by linarith
  have hxa : K*a<1 := lt_trans hxy hb
  have H₁ := den_pos C K a hC hx hxa
  have H₂ := den_pos C K b hC hy hb
  unfold moisture
  apply (div_lt_div_iff₀ H₁ H₂).2
  have hxy1 : K*a*(K*b)<1 := by
    have H := mul_lt_mul_of_pos_left hb (show 0<K*b by linarith)
    have HH := mul_le_mul_of_nonneg_right (le_of_lt hxy) hy
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0<K*b by linarith)]
  have hf : 0<1-K*a*(K*b)+C*(K*a*(K*b)) := by
    have H := mul_nonneg hC.le (mul_nonneg hx hy)
    linarith
  have E : 0<M*C*(K*b-K*a)*(1-K*a*(K*b)+C*(K*a*(K*b))) := mul_pos (mul_pos (mul_pos hM hC) (sub_pos.mpr hxy)) hf
  nlinarith only [E]

theorem zero_activity (M C K : ℝ) : moisture M C K 0=0 := by
  simp [moisture]

#print axioms den_pos
#print axioms strict_moisture
#print axioms zero_activity
end PhysicsPilot.Range0051_0100.N0076
