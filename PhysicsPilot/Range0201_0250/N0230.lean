import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Processes 10 (2022) 118 Eq8, dimensionless moisture ratio, t≥0, k>0 in inverse time^n, b inverse time. Finite-domain empirical fit, not article error. -/
namespace PhysicsPilot.Range0201_0250.N0230

noncomputable def mr (a k n b t : ℝ) := a*Real.exp (-k*t^n)+b*t
theorem negative_tail (a k n b t : ℝ) (ha:0<a) (hk:0<k) (ht:0≤t)
    (hb:b<0) (hh:a/(-b)<t) : mr a k n b t<0 := by
  have hp := Real.rpow_nonneg ht n
  have he : Real.exp (-k*t^n)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hbt := (div_lt_iff₀ (show 0 < -b by linarith)).mp hh
  have hf := mul_le_mul_of_nonneg_left he ha.le
  unfold mr
  linarith
theorem positive_tail (a k n b t : ℝ) (ha:0<a) (hb:0<b) (hh:1/b<t) :
    1<mr a k n b t := by
  have hbt := (div_lt_iff₀ hb).mp hh
  have he : 0<a*Real.exp (-k*t^n) := by positivity
  unfold mr
  linarith
#print axioms negative_tail
#print axioms positive_tail

end PhysicsPilot.Range0201_0250.N0230
