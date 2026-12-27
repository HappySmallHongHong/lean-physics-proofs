import Mathlib.Tactic
/-! Source-local time-variable typo: AAPT 2021 official Q30 solution p.2 prints
5t²=340(2.5−t), then t=0.085 s. This cannot be that fall-time variable;
the 0.085 figure is the rounded acoustic return time.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-Answers-with-solutions-2.pdf#page=2 -/
namespace PhysicsBatch07.PB2021Q30Erratum
theorem printed_time_not_solution : (5:ℝ)*(85/1000)^2 ≠ 340*(5/2-85/1000) := by norm_num
theorem sound_time_bounds (t s : ℝ) (ht:0≤t) (sum:t+s=5/2) (law:5*t^2=340*s) :
    84/1000<s ∧ s<86/1000 := by
  have hlo: 2414/1000<t := by
    by_contra! hn
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hn)]
  have hhi: t<2416/1000 := by
    by_contra! hn
    nlinarith [sq_nonneg (t-2416/1000)]
  constructor <;> linarith
#print axioms printed_time_not_solution
#print axioms sound_time_bounds
end PhysicsBatch07.PB2021Q30Erratum
