import Mathlib.Tactic
/-! Water 14 (2022) 2100 Eqs1–3, Sec4.2: hypothetical equal positive
hydraulic radii, s1,s2=sqrt hydraulic slope, common factor R^(2/3)=r.
Roughness n1=.07,n2=.08; area A1,A2 positive. Discharge ranking condition.
Not a field prediction. -/
namespace PhysicsBatch12.RiverManningComparison
theorem threshold (r s1 s2 A1 A2 : ℝ) (hr:0<r) (_hs1:0<s1)
    (hs2:0<s2) (hA1:0<A1) (_hA2:0<A2) :
    (r*s1/(7/100)<r*s2/(8/100) ↔ 8*s1<7*s2) ∧
    (A1*r*s1/(7/100)<A2*r*s2/(8/100) ↔ A2/A1>8*s1/(7*s2)) := by
  constructor
  · constructor <;> intro h
    · by_contra! hn
      nlinarith [mul_nonneg (le_of_lt hr) (sub_nonneg.mpr hn)]
    · nlinarith [mul_pos hr (sub_pos.mpr h)]
  · rw [gt_iff_lt,div_lt_div_iff₀ (show 0<7*s2 by positivity) hA1]
    constructor <;> intro h
    · by_contra! hn
      nlinarith [mul_nonneg (le_of_lt hr) (sub_nonneg.mpr hn)]
    · nlinarith [mul_pos hr (sub_pos.mpr h)]
#print axioms threshold
end PhysicsBatch12.RiverManningComparison
