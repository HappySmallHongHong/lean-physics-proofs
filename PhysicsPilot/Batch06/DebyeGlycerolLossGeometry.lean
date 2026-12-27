import Mathlib.Tactic

/-! Applied Sciences 16 (2026) 3661, Eq (1) for pure single-relaxation dielectric response in glycerol-water dielectric spectroscopy. No additive conductivity term or broadening, loss magnitude positive by convention. Prove exact normalized semicircle and maximum. https://www.mdpi.com/2076-3417/16/8/3661 -/
namespace PhysicsBatch06.DebyeGlycerolLossGeometry
noncomputable def xpart (x:ℝ):ℝ := 1/(1+x^2)
noncomputable def loss (x:ℝ):ℝ := x/(1+x^2)
theorem semicircle (x:ℝ) :
    (xpart x-1/2)^2+(loss x)^2=1/4 := by
  unfold xpart loss
  field_simp [show 1+x^2≠0 by positivity]
  ring
theorem peak_bound (x:ℝ) : loss x≤1/2 := by
  unfold loss
  apply (div_le_iff₀ (show 0<1+x^2 by positivity)).2
  nlinarith [sq_nonneg (x-1)]
theorem peak_iff (x:ℝ) : loss x=1/2 ↔ x=1 := by
  unfold loss
  constructor
  · intro h
    have he := (div_eq_iff (show 1+x^2≠0 by positivity)).1 h
    have hh:(x-1)^2=0 := by nlinarith
    nlinarith [sq_nonneg (x-1)]
  · intro h; rw [h]; norm_num
theorem physical_peak (Δ τ ω:ℝ) (hΔ:0<Δ) (hτ:0<τ) :
    Δ*loss (ω*τ)≤Δ/2 ∧ (Δ*loss (ω*τ)=Δ/2 ↔ ω=1/τ) := by
  constructor
  · have h := mul_le_mul_of_nonneg_left (peak_bound (ω*τ)) hΔ.le
    linarith
  constructor
  · intro h
    have hp : Δ*(loss (ω*τ)-1/2)=0 := by linarith
    have hh:= (mul_eq_zero.mp hp).resolve_left hΔ.ne'
    have hx:ω*τ=1 := (peak_iff _).1 (by linarith)
    exact (eq_div_iff hτ.ne').2 hx
  · intro h
    have hx := (eq_div_iff hτ.ne').1 h
    rw [(peak_iff _).2 hx]
    ring
#print axioms semicircle
#print axioms peak_bound
#print axioms peak_iff
#print axioms physical_peak
end PhysicsBatch06.DebyeGlycerolLossGeometry
