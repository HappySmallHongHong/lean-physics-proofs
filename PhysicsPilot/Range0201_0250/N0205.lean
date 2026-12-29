import Mathlib.Tactic
/-! AAPT 2015 Q9 p3. Constant accelerations, positive gap on [0,1].
The exact relative-gap maximum lies within the interval. -/
namespace PhysicsPilot.Range0201_0250.N0205
noncomputable def gap (t : ℝ) := 45 + (37/10)*t - 2*t^2
theorem maximum (t : ℝ) : gap t ≤ gap (37/40) := by
  unfold gap
  nlinarith [sq_nonneg (t - 37/40)]
theorem source_interval (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 < gap t ∧ gap 0 < gap 1 ∧ 0 < (37/40:ℝ) ∧ (37/40:ℝ) < 1 := by
  have hsq : t^2 ≤ t := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  unfold gap
  constructor
  · nlinarith
  · norm_num
theorem rising (s t : ℝ) (hst:s<t) (ht:t≤37/40) : gap s<gap t := by
  have hp := mul_pos (sub_pos.mpr hst) (show 0<37/10-2*(s+t) by linarith)
  unfold gap
  nlinarith
theorem falling (s t : ℝ) (hs:37/40≤s) (hst:s<t) : gap t<gap s := by
  have hp := mul_pos (sub_pos.mpr hst) (show 0<2*(s+t)-37/10 by linarith)
  unfold gap
  nlinarith
#print axioms rising
#print axioms falling
#print axioms maximum
#print axioms source_interval
end PhysicsPilot.Range0201_0250.N0205
