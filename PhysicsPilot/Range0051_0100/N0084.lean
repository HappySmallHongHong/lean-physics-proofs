import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Study and Development of a Fluorescence Based Sensor System for Monitoring
Oxygen in Wine Production: The WOW Project (Sensors, 2018), Eq. 12.
https://pmc.ncbi.nlm.nih.gov/articles/PMC5948562/
Positive lifetime in the linear Stern–Volmer model. Exact oxygen inverse,
monotonicity, and explicitly calibrated two-point prediction. -/
namespace PhysicsPilot.Range0051_0100.N0084
noncomputable def lifetime (t₀ K c : ℝ) := t₀/(1+K*c)
noncomputable def concentration (t₀ K t : ℝ) := (t₀/t-1)/K

theorem inverse (t₀ K c : ℝ) (ht : 0<t₀) (hK : 0<K) (hc : 0≤c) :
    concentration t₀ K (lifetime t₀ K c)=c := by
  have hd : 0<1+K*c := by positivity
  unfold concentration lifetime
  field_simp [ne_of_gt ht,ne_of_gt hK,ne_of_gt hd]

theorem decreases (t₀ K c d : ℝ) (ht : 0<t₀) (hK : 0<K)
    (hc : 0≤c) (hcd : c<d) : lifetime t₀ K d<lifetime t₀ K c := by
  have hd : 0≤d := by linarith
  unfold lifetime
  apply div_lt_div_of_pos_left ht (by positivity)
  nlinarith [mul_pos hK (sub_pos.mpr hcd)]

theorem two_point_calibration (t₀ K c₁ c₂ : ℝ) (ht : 0<t₀)
    (hK : 0<K) (h₁ : 0≤c₁) (hc : c₁<c₂) :
    (t₀/lifetime t₀ K c₂-t₀/lifetime t₀ K c₁)/(c₂-c₁)=K := by
  have h₂ : 0≤c₂ := by linarith
  have hd₁ : 0<1+K*c₁ := by positivity
  have hd₂ : 0<1+K*c₂ := by positivity
  unfold lifetime
  field_simp [ne_of_gt ht,ne_of_gt hd₁,ne_of_gt hd₂,ne_of_gt (sub_pos.mpr hc)]
  ring

#print axioms inverse
#print axioms decreases
#print axioms two_point_calibration
end PhysicsPilot.Range0051_0100.N0084
