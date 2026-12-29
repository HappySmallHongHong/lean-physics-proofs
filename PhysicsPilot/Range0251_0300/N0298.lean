import Mathlib.Tactic
/- Source: https://nvlpubs.nist.gov/nistpubs/ir/2013/NIST.IR.7383e2013.pdf#page=14
Tanaka et al. Metrologia 38(2001)301–309; NISTIR7383 (2013) p14,
Eq1 recommended mathematical formula for air-free water between 0 and 40 °C.
Treat printed decimals as exact model coefficients, not exact empirical data. -/
namespace PhysicsPilot.Range0251_0300.N0298
noncomputable def rho (t : ℝ) :=
  (99997495/100000:ℝ)*(1-(t-3983035/1000000)^2*(t+301797/1000)/
    ((5225289/10)*(t+6934881/100000)))
theorem unique_maximum (t : ℝ) (ht:0≤t) (_hu:t≤40) :
    rho t≤rho (3983035/1000000) ∧ (rho t=rho (3983035/1000000) ↔ t=3983035/1000000) := by
  have hden:0<(5225289/10:ℝ)*(t+6934881/100000):=by positivity
  have hnum : 0≤(t-3983035/1000000)^2*(t+301797/1000) := by positivity
  have hfrac := div_nonneg hnum hden.le
  have hpos:0<(99997495/100000:ℝ):=by norm_num
  have hc:rho (3983035/1000000)=(99997495/100000:ℝ):=by norm_num [rho]
  rw [hc]
  unfold rho
  refine ⟨by nlinarith [mul_nonneg hpos.le hfrac],?_⟩
  constructor
  · intro he
    have hz:(t-3983035/1000000)^2*(t+301797/1000)/((5225289/10)*(t+6934881/100000))=0 := by
      apply (mul_left_cancel₀ hpos.ne')
      nlinarith
    have hn := (div_eq_zero_iff.mp hz).resolve_right hden.ne'
    have hs := (mul_eq_zero.mp hn).resolve_right (by positivity : t+301797/1000≠0)
    nlinarith
  · intro h;rw [h];norm_num
#print axioms unique_maximum
end PhysicsPilot.Range0251_0300.N0298
