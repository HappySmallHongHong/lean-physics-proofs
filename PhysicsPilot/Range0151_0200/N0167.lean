import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! AAPT 2017 Q25 p6: 9m/s uphill, vertical rise 2.60m, g10, 30° incline; work-energy per mass with cos30=√3/2, path 5.2m. Correct result in .321–.323; official intermediate arithmetic typo does not change choice B. -/
namespace PhysicsPilot.Range0151_0200.N0167
theorem source (mu c : ℝ) (hc : 0<c) (hc2 : c^2=3/4)
    (h : 81/2=26+52*c*mu) :
    52*c*mu=29/2 ∧ 0.321<mu ∧ mu<0.323 := by
  have hcl : 0.866<c := by by_contra! hn; nlinarith
  have hcu : c<0.867 := by by_contra! hn; nlinarith
  have hm : 0<mu := by nlinarith [mul_nonneg hc.le (by positivity : (0:ℝ)≤52)]
  refine ⟨by linarith,?_,?_⟩
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hc.le]
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hc.le]
#print axioms source
end PhysicsPilot.Range0151_0200.N0167
