import Mathlib.Tactic
/-! AAPT 2023 PhysicsBowl Q23 p.5. Ideal small-amplitude pendulum clock, period
1s at ground; elevation 320m. Spherical Earth with R=6.4e6m (official solution),
inverse-square gravity and period squared inversely proportional to gravity.
Exact accrued clock lag differs slightly from first-order 4.32s.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=5 -/
namespace PhysicsPilot.Range0051_0100.N0068
theorem period_at_height (g₀ g R h T:ℝ) (hR:0<R) (hh:0≤h)
    (hg₀:0<g₀) (hT:0≤T)
    (grav:g*(R+h)^2=g₀*R^2) (period:g*T^2=g₀) :
    T=(R+h)/R := by
  have hhp : 0<R+h := by linarith
  have hsq : R^2*T^2=(R+h)^2 := by
    apply (mul_left_cancel₀ hg₀.ne')
    linear_combination (R+h)^2*period-T^2*grav
  have hs : (R*T)^2=(R+h)^2 := by nlinarith
  have he: R*T=R+h := (sq_eq_sq₀ (mul_nonneg hR.le hT) hhp.le).mp hs
  apply (eq_div_iff hR.ne').2
  linarith
theorem answer (g₀ g T lag:ℝ) (hg₀:0<g₀) (hT:0≤T)
    (grav:g*(6400000+320)^2=g₀*6400000^2) (period:g*T^2=g₀)
    (clock:lag=86400-86400/T) :
    T=20001/20000 ∧ lag=86400/20001 ∧ 4.315<lag ∧ lag<4.325 := by
  have ht := period_at_height g₀ g 6400000 320 T (by norm_num) (by norm_num) hg₀ hT grav period
  have hval:T=20001/20000 := by rw [ht];norm_num
  rw [hval] at clock
  have hl:lag=86400/20001 := by linarith
  rw [hl]
  norm_num [hval]
#print axioms period_at_height
#print axioms answer
end PhysicsPilot.Range0051_0100.N0068
