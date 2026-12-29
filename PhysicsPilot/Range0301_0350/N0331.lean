import Mathlib

/- Source: https://www.itu.int/dms_pubrec/itu-r/rec/bt/R-REC-BT.2100-2-201807-S%21%21PDF-E.pdf#page=8
HLG OETF branch join under the stated constants; exact real formulation. -/
namespace PhysicsPilot.Range0301_0350.N0331
noncomputable section

def a : ℝ := 0.17883277
def b : ℝ := 1-4*a
def c : ℝ := 1/2-a*Real.log (4*a)
def low (e : ℝ) := Real.sqrt (3*e)
def high (e : ℝ) := a*Real.log (12*e-b)+c
theorem join : low (1/12)=1/2 ∧ high (1/12)=1/2 := by
  constructor
  · unfold low
    rw [show (3:ℝ)*(1/12)= (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ)≤1/2)]
  · unfold high c b
    rw [show (12:ℝ)*(1/12)-(1-4*a)=4*a by ring]
    ring
theorem displayed_slope_join :
  3/(2*Real.sqrt (3*(1/12))) = (12*a)/(12*(1/12)-b) := by
  have hl := join.1
  unfold low at hl
  rw [hl]
  unfold b a
  norm_num

end
#print axioms join
#print axioms displayed_slope_join
end PhysicsPilot.Range0301_0350.N0331
