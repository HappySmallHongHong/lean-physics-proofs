import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
/- Source: https://www.mdpi.com/2072-4292/5/10/4735
Remote Sensing 5(10)4735 Eq19a Prata clear-sky empirical emissivity
ε=1−(1+W)exp(−√(1.2+3W)). W≥0 in source units; abstract climate model,
not practical forecasting or environmental operations. -/
namespace PhysicsPilot.Range0301_0350.N0301
noncomputable def emissivity (W : ℝ) := 1-(1+W)*Real.exp (-Real.sqrt (6/5+3*W))
theorem derivative (W : ℝ) (hW:0≤W) :
    HasDerivAt emissivity
      (Real.exp (-Real.sqrt (6/5+3*W))*(3*(1+W)/(2*Real.sqrt (6/5+3*W))-1)) W := by
  have hb:0<6/5+3*W:=by positivity
  have ha:HasDerivAt (fun u:ℝ=>6/5+3*u) 3 W:=by
    simpa using (hasDerivAt_const W (6/5:ℝ)).add ((hasDerivAt_id W).const_mul 3)
  have hs:=ha.sqrt hb.ne'
  have he:=hs.neg.exp
  have h1:HasDerivAt (fun u:ℝ=>1+u) 1 W:=by simpa using (hasDerivAt_const W (1:ℝ)).add (hasDerivAt_id W)
  unfold emissivity
  convert (hasDerivAt_const W (1:ℝ)).sub (h1.mul he) using 1
  simp
  ring
theorem positive_slope (W : ℝ) (hW:0≤W) :
    0<Real.exp (-Real.sqrt (6/5+3*W))*(3*(1+W)/(2*Real.sqrt (6/5+3*W))-1) := by
  have hs:0<Real.sqrt (6/5+3*W):=Real.sqrt_pos.2 (by positivity)
  have hs2:(Real.sqrt (6/5+3*W))^2=6/5+3*W:=Real.sq_sqrt (by positivity)
  have hc:2*Real.sqrt (6/5+3*W)<3*(1+W):=by nlinarith [sq_nonneg W]
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr ((lt_div_iff₀ (by positivity : 0<2*Real.sqrt (6/5+3*W))).2 (by simpa using hc)))
theorem below_one (W : ℝ) (hW:0≤W) : emissivity W<1 := by
  unfold emissivity
  have h:0<(1+W)*Real.exp (-Real.sqrt (6/5+3*W)):=by positivity
  linarith
#print axioms derivative
#print axioms positive_slope
#print axioms below_one
end PhysicsPilot.Range0301_0350.N0301
