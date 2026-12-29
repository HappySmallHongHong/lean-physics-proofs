import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2010.pdf#page=7
2010 AAPT PhysicsBowl Q29. Dropped ball, uniform gravity, ideal vacuum classroom only. -/
namespace PhysicsPilot.Range0301_0350.N0306
theorem half_time_ratio (g h t u : ℝ) (hg:0<g) (ht:0<t) (_hu:0≤u)
    (h1:g*t^2=h) (h2:g*(t+u)^2=2*h) :
    (u/t)^2+2*(u/t)=1 := by
  have he : g*((t+u)^2-2*t^2)=0 := by rw [mul_sub]; nlinarith
  have hh := (mul_eq_zero.mp he).resolve_left hg.ne'
  field_simp [ht.ne']
  nlinarith
theorem source_answer (g h t u : ℝ) (hg:0<g) (ht:0<t) (hu:0≤u)
    (h1:g*t^2=h) (h2:g*(t+u)^2=2*h) :
    41/100 < u/t ∧ u/t < 42/100 := by
  have hr:=half_time_ratio g h t u hg ht hu h1 h2
  have hn:0≤u/t:=div_nonneg hu ht.le
  constructor
  · by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0≤u/t+241/100)]
  · by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0≤u/t+242/100)]
#print axioms half_time_ratio
#print axioms source_answer
end PhysicsPilot.Range0301_0350.N0306
