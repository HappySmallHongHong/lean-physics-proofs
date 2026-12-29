import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://journals.ametsoc.org/view/journals/apme/50/11/jamc-d-11-0143.1.xml
Stull JAMC 2011 Eq1. For fixed RH in documented model domain, empirical wet-bulb approximation, mathematical dependence on dry temperature only. No heat-safety prediction. -/
namespace PhysicsPilot.Range0301_0350.N0321
noncomputable def model (T R : ℝ) :=
    T*Real.arctan (0.151977*Real.sqrt (R+8.313659))+Real.arctan (T+R)
    -Real.arctan (R-1.676331)+0.00391838*R^(3/2:ℝ)*Real.arctan (0.023101*R)-4.686035
theorem dry_increasing (R x y : ℝ) (hR:0≤R) (hxy:x<y) :
    model x R<model y R := by
  unfold model
  have hp:0<0.151977*Real.sqrt (R+8.313659):=by positivity
  have ha:0<Real.arctan (0.151977*Real.sqrt (R+8.313659)):=by simpa using Real.arctan_lt_arctan hp
  have hb:=Real.arctan_strictMono (by linarith : x+R<y+R)
  nlinarith [mul_pos (sub_pos.mpr hxy) ha]
#print axioms dry_increasing
end PhysicsPilot.Range0301_0350.N0321
