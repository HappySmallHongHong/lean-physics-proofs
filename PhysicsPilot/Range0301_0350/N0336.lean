import Mathlib

/- Source: https://www.renesas.com/en/document/apn/an9789-audio-quality-measurement-primer#page=7
Renesas AN9789 Eq13 unnormalized frequency-response magnitude squared; rounded 738 constant. -/
namespace PhysicsPilot.Range0301_0350.N0336
noncomputable section

def sqResponse (f : ℝ) :=
  (12200^2*f^4)^2/((f^2+20.6^2)^2*(f^2+12200^2)^2*(f^2+107.7^2)*(f^2+738^2))
theorem at_zero : sqResponse 0=0 := by norm_num [sqResponse]
theorem positive (f : ℝ) (hf : 0<f) : 0<sqResponse f := by unfold sqResponse; positivity
theorem bound_high (f : ℝ) (hf : 0<f) : sqResponse f < (12200/f)^4 := by
  have h1 : (0:ℝ)<f^2 := by positivity
  have h2 : f^2 < f^2+20.6^2 := by norm_num
  have h3 : f^2 < f^2+12200^2 := by norm_num
  have h4 : f^2 < f^2+107.7^2 := by norm_num
  have h5 : f^2 < f^2+738^2 := by norm_num
  have ha : (f^2)^2 < (f^2+20.6^2)^2 := by nlinarith
  have hb : (f^2)^2 < (f^2+12200^2)^2 := by nlinarith
  have hc := mul_lt_mul_of_pos_left hb (by positivity : 0<(f^2)^2)
  have hd := mul_lt_mul_of_pos_right ha (by positivity : 0<(f^2+12200^2)^2)
  have he := mul_lt_mul_of_pos_right (lt_trans hc hd) (by positivity : 0<f^2)
  have hi := mul_lt_mul_of_pos_left h4 (by positivity : 0<(f^2+20.6^2)^2*(f^2+12200^2)^2)
  have hj := mul_lt_mul_of_pos_right (lt_trans he hi) (by positivity : 0<f^2)
  have hk := mul_lt_mul_of_pos_left h5 (by positivity : 0<(f^2+20.6^2)^2*(f^2+12200^2)^2*(f^2+107.7^2))
  have hden : f^12 < (f^2+20.6^2)^2*(f^2+12200^2)^2*(f^2+107.7^2)*(f^2+738^2) := by
    calc f^12 = (f^2)^2*(f^2)^2*f^2*f^2 := by ring
      _ < _ := lt_trans hj hk
  unfold sqResponse
  rw [div_pow]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  calc (12200^2*f^4)^2*f^4 = 12200^4*f^12 := by ring
    _ < _ := by exact mul_lt_mul_of_pos_left hden (by positivity)

end
#print axioms at_zero
#print axioms positive
#print axioms bound_high
end PhysicsPilot.Range0301_0350.N0336
