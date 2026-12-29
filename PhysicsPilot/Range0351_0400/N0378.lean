import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Pure vegetation reflectance algebra: original EVI and two-band EVI2 comparison. -/
-- Primary source: https://hodari.ece.arizona.edu/documents/dataviewer/EVI2_Paper_Huete.pdf#page=7
namespace PhysicsPilot.Range0351_0400.N0378
noncomputable section

def evi (n r b : ℝ) := 2.5*(n-r)/(n+6*r-7.5*b+1)
def evi2 (n r : ℝ) := 2.5*(n-r)/(n+2.4*r+1)
theorem equality (n r b : ℝ) (h1 : 0<n+6*r-7.5*b+1) (h2 : 0<n+2.4*r+1) :
    evi n r b=evi2 n r ↔ n=r ∨ b=0.48*r := by
  unfold evi evi2
  rw [div_eq_div_iff (ne_of_gt h1) (ne_of_gt h2)]
  have h : 2.5*(n-r)*(n+2.4*r+1)-2.5*(n-r)*(n+6*r-7.5*b+1)=18.75*(n-r)*(b-0.48*r) := by ring
  constructor
  · intro he
    have hz : (n-r)*(b-0.48*r)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h|h
    · left; linarith
    · right; linarith
  · rintro (h|h)
    · rw [show n-r=0 by linarith]
      ring
    · rw [h]; ring
-- Rounded coefficient comparison; no empirical error claim.
theorem rounded_coefficient : (2.4:ℝ)-(6-7.5/2.08)=3/520 := by norm_num

theorem positive_difference_iff (n r b : ℝ) (h1 : 0<n+6*r-7.5*b+1) (h2 : 0<n+2.4*r+1) :
    evi2 n r < evi n r b ↔ 0<(n-r)*(b-0.48*r) := by
  unfold evi evi2
  rw [div_lt_div_iff₀ h2 h1]
  have he : 2.5*(n-r)*(n+2.4*r+1)-2.5*(n-r)*(n+6*r-7.5*b+1)=18.75*(n-r)*(b-0.48*r) := by ring
  constructor <;> intro h <;> nlinarith

end
#print axioms positive_difference_iff
#print axioms equality
#print axioms rounded_coefficient
end PhysicsPilot.Range0351_0400.N0378
