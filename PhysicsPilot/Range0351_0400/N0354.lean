import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- UNESCO EOS-80 atmospheric pressure zero-Celsius specialization, r is nonnegative square root of practical salinity. -/
-- Primary source: https://www.jodc.go.jp/jodcweb/info/ioc_doc/UNESCO_tech/059832eb.pdf#page=21
namespace PhysicsPilot.Range0351_0400.N0354
noncomputable section

def rho (r : ℝ) := 999.842594+0.824493*r^2-0.00572466*r^3+0.00048314*r^4
theorem fresh_endpoint : rho 0=999.842594 := by norm_num [rho]
theorem increasing (x y : ℝ) (hx : 0≤x) (hxy : x<y) (hy : y≤7) : rho x<rho y := by
  have hy0 : 0<y := lt_of_le_of_lt hx hxy
  have hx1 : x≤7 := le_trans (le_of_lt hxy) hy
  have hx2 : x^2≤7*x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have hy2 : y^2≤7*y := by nlinarith [mul_nonneg (le_of_lt hy0) (sub_nonneg.mpr hy)]
  have hxy1 : x*y≤7*x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hy)]
  have hxy2 : x*y≤7*y := by nlinarith [mul_nonneg (le_of_lt hy0) (sub_nonneg.mpr hx1)]
  have hp : 0≤x^3+x^2*y+x*y^2+y^3 := by positivity
  have hsum : 0<x+y := by linarith
  have hcoef : 0<0.824493*(x+y)-0.00572466*(x^2+x*y+y^2)+0.00048314*(x^3+x^2*y+x*y^2+y^3) := by nlinarith
  have hprod:=mul_pos (sub_pos.mpr hxy) hcoef
  unfold rho
  nlinarith only [hprod]

end
#print axioms fresh_endpoint
#print axioms increasing
end PhysicsPilot.Range0351_0400.N0354
