import Mathlib

/- Source: https://www.mdpi.com/2073-4441/17/22/3268
Buck water saturation exponent with 1996 constants, mathematical shape on 0–100. -/
namespace PhysicsPilot.Range0301_0350.N0339
noncomputable section

def exponent (t : ℝ) := (18.678-t/234.5)*t/(257.14+t)
theorem increasing (x y : ℝ) (hx : 0≤x) (hxy : x<y) (hy : y≤100) : exponent x<exponent y := by
  have hyy : 0≤y := le_trans hx (le_of_lt hxy)
  have hxx : x≤100 := le_trans (le_of_lt hxy) hy
  unfold exponent
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hxyb : x*y≤10000 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxx) hyy]
  have hcoef2 : 0 < 18.678*257.14*234.5-(257.14*(x+y)+x*y) := by nlinarith
  have hcoef : 0<18.678*257.14-(257.14*(x+y)+x*y)/234.5 := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by norm_num : (0:ℝ)<234.5)).2
    linarith
  calc
    (18.678-x/234.5)*x*(257.14+y) < (18.678-x/234.5)*x*(257.14+y) +
        (y-x)*(18.678*257.14-(257.14*(x+y)+x*y)/234.5) := by
      linarith [mul_pos (sub_pos.mpr hxy) hcoef]
    _ = _ := by ring
theorem saturation_increasing (x y : ℝ) (hx : 0≤x) (hxy : x<y) (hy : y≤100) :
  0.61121*Real.exp (exponent x)<0.61121*Real.exp (exponent y) :=
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (increasing x y hx hxy hy)) (by norm_num)

end
#print axioms increasing
#print axioms saturation_increasing
end PhysicsPilot.Range0301_0350.N0339
