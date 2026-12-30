import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://doi.org/10.1016/0038-092X(82)90302-4
namespace PhysicsPilot.Range0351_0400.N0394
noncomputable section

def low (k : ℝ) := 1-0.09*k
def mid (k : ℝ) := 0.9511-0.1604*k+4.388*k^2-16.638*k^3+12.336*k^4
def high : ℝ := 0.165
theorem rounded_joins : mid 0.22-low 0.22= -425631/1562500000 ∧
    mid 0.8-high=337/1250000 := by norm_num [mid,low,high]
def basis (s : ℝ) := (1-s)^4+4*s*(1-s)^3+6*s^2*(1-s)^2+4*s^3*(1-s)+s^4
theorem bernstein (s : ℝ) :
    mid (0.22+0.58*s)=1531136869/1562500000*(1-s)^4+
    1203140883/1250000000*(4*s*(1-s)^3)+72777899/93750000*(6*s^2*(1-s)^2)+
    1740403/12500000*(4*s^3*(1-s))+206587/1250000*s^4 := by
  unfold mid
  ring
theorem mid_bounded (s : ℝ) (hs : 0≤s) (hs1 : s≤1) :
    0≤mid (0.22+0.58*s) ∧ mid (0.22+0.58*s)≤1 := by
  have hS : 0≤1-s := by linarith
  have h0 : 0≤(1-s)^4 := by positivity
  have h1 : 0≤4*s*(1-s)^3 := by positivity
  have h2 : 0≤6*s^2*(1-s)^2 := by positivity
  have h3 : 0≤4*s^3*(1-s) := by positivity
  have h4 : 0≤s^4 := by positivity
  have hb : basis s=1 := by unfold basis; ring
  rw [bernstein]
  constructor
  · positivity
  · unfold basis at hb
    have c0 := mul_le_mul_of_nonneg_right (show (1531136869:ℝ)/1562500000≤1 by norm_num) h0
    have c1 := mul_le_mul_of_nonneg_right (show (1203140883:ℝ)/1250000000≤1 by norm_num) h1
    have c2 := mul_le_mul_of_nonneg_right (show (72777899:ℝ)/93750000≤1 by norm_num) h2
    have c3 := mul_le_mul_of_nonneg_right (show (1740403:ℝ)/12500000≤1 by norm_num) h3
    have c4 := mul_le_mul_of_nonneg_right (show (206587:ℝ)/1250000≤1 by norm_num) h4
    linarith

end
#print axioms rounded_joins
#print axioms bernstein
#print axioms mid_bounded
end PhysicsPilot.Range0351_0400.N0394
