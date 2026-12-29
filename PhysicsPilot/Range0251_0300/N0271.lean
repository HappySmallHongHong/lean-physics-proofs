import Mathlib.Tactic
/- Source: https://www.mdpi.com/2073-8994/15/6/1281
Symmetry 15(6)1281 Eq33, normalized Cole-Cole loss, x=(ωτ)^α>0, c=cos(πα/2)≥0 and s=sin(πα/2)>0 for 0<α≤1. Source specific non-Debye loss peak, not Debye circle. -/
namespace PhysicsPilot.Range0251_0300.N0271
noncomputable def loss (c s x : ℝ) := s*x/(x^2+2*c*x+1)
theorem peak (c s x : ℝ) (hc:0≤c) (hs:0<s) (hx:0<x) :
    loss c s x ≤ loss c s 1 ∧ (loss c s x=loss c s 1 ↔ x=1) := by
  have hp : 0<x^2+2*c*x+1 := by positivity
  have hq : 0<(1:ℝ)^2+2*c*1+1 := by positivity
  unfold loss
  constructor
  · apply (div_le_div_iff₀ hp hq).2
    nlinarith [mul_nonneg hs.le (sq_nonneg (x-1))]
  · constructor
    · intro h
      have h1 := (div_eq_div_iff hp.ne' hq.ne').mp h
      have h2 : s*(x-1)^2=0 := by linear_combination -h1
      have hz := (mul_eq_zero.mp h2).resolve_left hs.ne'
      nlinarith [sq_eq_zero_iff.mp hz]
    · rintro rfl; rfl
theorem inverse_symmetry (c s x : ℝ) (hc:0≤c) (hx:0<x) :
    loss c s (1/x)=loss c s x := by
  have h1 : 0<x^2+2*c*x+1 := by positivity
  have h2 : 0<(1/x)^2+2*c*(1/x)+1 := by positivity
  unfold loss
  field_simp [hx.ne',h1.ne',h2.ne']; ring
#print axioms peak
#print axioms inverse_symmetry
end PhysicsPilot.Range0251_0300.N0271
