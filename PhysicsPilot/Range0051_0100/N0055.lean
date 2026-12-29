import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! An Easy Method for Pressure Measurement in Microchannels Using Trapped Air
Compression in a One-End-Sealed Capillary, Micromachines 11 (2020) 914,
equations (28)–(30), https://www.mdpi.com/2072-666X/11/10/914
Ideal source calibration: p_relative = K h/(L−h); K=100.79 kPa (corrected
ambient factor). The positive calibration is invertible, and the pressure
increment for a fixed 0.5 mm readout step increases strictly with h.
We prove for arbitrary positive readout step, including the source value.
-/
namespace PhysicsPilot.Range0051_0100.N0055

noncomputable def relative (K L h : ℝ) := K*h/(L-h)
noncomputable def resolution (K L h δ : ℝ) := K*L*δ/((L-h-δ)*(L-h))

theorem inverse_height (K L h p : ℝ) (hK : 0<K) (hh : 0≤h) (hL : h<L) (hp : 0≤p) :
    p=relative K L h ↔ h=L*p/(K+p) := by
  have hden : 0<L-h := sub_pos.mpr hL
  unfold relative
  constructor
  · intro H
    have hp : 0≤p := by rw [H]; positivity
    have hpK : K+p≠0 := by positivity
    apply (eq_div_iff hpK).mpr
    have H' := (eq_div_iff (ne_of_gt hden)).mp H
    nlinarith
  · intro H
    have hpK : K+p≠0 := by positivity
    have H' := (eq_div_iff hpK).mp H
    apply (eq_div_iff (ne_of_gt hden)).mpr
    nlinarith

theorem increment (K L h δ : ℝ) (hdom : h+δ<L) (hδ : 0<δ) :
    relative K L (h+δ)-relative K L h=resolution K L h δ := by
  have h1 : L-h-δ≠0 := by linarith
  have h2 : L-h≠0 := by linarith
  have h3 : L-(h+δ)≠0 := by linarith
  unfold relative resolution
  field_simp [h1,h2,h3]; ring

theorem resolution_increases (K L h₁ h₂ δ : ℝ) (hK : 0<K) (hL : 0<L)
    (hδ : 0<δ) (hh : h₁<h₂) (hdom : h₂+δ<L) :
    resolution K L h₁ δ < resolution K L h₂ δ := by
  unfold resolution
  have h11 : 0<L-h₁-δ := by linarith
  have h12 : 0<L-h₁ := by linarith
  have h21 : 0<L-h₂-δ := by linarith
  have h22 : 0<L-h₂ := by linarith
  apply div_lt_div_of_pos_left (by positivity)
  · positivity
  · exact (mul_lt_mul_of_pos_right (by linarith : L-h₂-δ<L-h₁-δ) h22).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) h11.le)

#print axioms inverse_height
#print axioms increment
#print axioms resolution_increases
end PhysicsPilot.Range0051_0100.N0055
