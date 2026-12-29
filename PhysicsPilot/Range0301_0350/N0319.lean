import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.mdpi.com/2073-4441/12/10/2944
Water 12(10)2944 Eq2, Harkins–Jura model linearizes reciprocal squared equilibrium adsorption against log concentration. Domain explicitly positive and denominator positive. -/
namespace PhysicsPilot.Range0301_0350.N0319
noncomputable def bracket (α β c : ℝ) := α+β*Real.log c
theorem two_point (α β c1 c2 q1 q2 : ℝ) (h1:1/q1^2=bracket α β c1)
    (h2:1/q2^2=bracket α β c2) :
    1/q2^2-1/q1^2=β*(Real.log c2-Real.log c1) := by rw [h1,h2]; unfold bracket; ring
theorem adsorption_increasing (α β x y qx qy : ℝ) (hx:0<x) (hxy:x<y)
    (hb:β<0) (hqx:0<qx) (hqy:0<qy)
    (h1:1/qx^2=bracket α β x) (h2:1/qy^2=bracket α β y) : qx<qy := by
  have hlog:=Real.log_lt_log hx hxy
  have hh:=two_point α β x y qx qy h1 h2
  have hneg:β*(Real.log y-Real.log x)<0:=mul_neg_of_neg_of_pos hb (sub_pos.mpr hlog)
  have hi:1/qy^2<1/qx^2:=by linarith
  have hp:0<qy^2:=by positivity
  have hq:0<qx^2:=by positivity
  have hs:qx^2<qy^2:=by
    have h:1*qx^2<1*qy^2:=(div_lt_div_iff₀ hp hq).1 hi
    linarith
  by_contra! hh'
  nlinarith [mul_nonneg (sub_nonneg.mpr hh') (by linarith : 0≤qx+qy)]
#print axioms two_point
#print axioms adsorption_increasing
end PhysicsPilot.Range0301_0350.N0319
