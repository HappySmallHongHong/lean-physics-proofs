import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0128
-- AAPT 2019 Q17 p5: sphere volume 4πr³/3. Exact endpoint errors differ;
-- the textbook differential uncertainty is the linear term, not exact enclosure.
theorem endpoint_errors (c r d : ℝ) (hc : 0<c) (hr : 0<r) (hd : 0<d) :
    c*(r+d)^3-c*r^3 = 3*c*r^2*d+3*c*r*d^2+c*d^3 ∧
    c*r^3-c*(r-d)^3 = 3*c*r^2*d-3*c*r*d^2+c*d^3 ∧
    c*(r+d)^3-c*r^3 > c*r^3-c*(r-d)^3 := by
  refine ⟨by ring, by ring, ?_⟩
  have hp : 0 < 6*c*r*d^2 := by positivity
  nlinarith [show c*(r+d)^3-c*r^3-(c*r^3-c*(r-d)^3)=6*c*r*d^2 by ring]
theorem normalized_linear_uncertainty : 4*(1.96:ℝ)^2*0.01 = 0.153664 := by norm_num
-- Decimal enclosure given elementary pi bounds (kept explicit to avoid
-- numerical oracle trust); the coefficient above multiplies pi.
theorem decimal_estimate (p : ℝ) (hlo : 3.14<p) (hhi : p<3.15) :
    31.5<(4*p/3)*(1.96:ℝ)^3 ∧ (4*p/3)*(1.96:ℝ)^3<31.7 ∧
    0.48<4*p*(1.96:ℝ)^2*0.01 ∧ 4*p*(1.96:ℝ)^2*0.01<0.49 := by
  norm_num at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
#print axioms decimal_estimate
#print axioms endpoint_errors
#print axioms normalized_linear_uncertainty
end PhysicsPilot.Range0101_0150.N0128
