import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- TEOS-10 Appendix E practical salinity polynomial, r is square root of conductivity ratio. -/
-- Primary source: https://www.jodc.go.jp/jodcweb/info/ioc_doc/Manual/188170e.pdf#page=147
namespace PhysicsPilot.Range0351_0400.N0352
noncomputable section

def A (r : ℝ) := 0.0080-0.1692*r+25.3851*r^2+14.0941*r^3-7.0261*r^4+2.7081*r^5
def B (r : ℝ) := 0.0005-0.0056*r-0.0066*r^2-0.0375*r^3+0.0636*r^4-0.0144*r^5
def sal (r t : ℝ) := A r+(t-15)/(1+0.0162*(t-15))*B r
theorem reference : A 1=35 ∧ B 1=0 := by norm_num [A,B]
theorem reference_temperature_invariance (t : ℝ) : sal 1 t=35 := by simp [sal,reference.1,reference.2]
theorem standard_temperature (r : ℝ) : sal r 15=A r := by norm_num [sal]
theorem local_increasing (x y : ℝ) (hx : 0.8≤x) (hxy : x<y) (hy : y≤1.1) : A x<A y := by
  have hx0 : 0≤x := by linarith
  have hy0 : 0≤y := by linarith
  have hx1 : x≤1.1 := by linarith
  have xx : x^2≤1.1^2 := by exact pow_le_pow_left₀ hx0 hx1 2
  have yy : y^2≤1.1^2 := by exact pow_le_pow_left₀ hy0 hy 2
  have x3 : x^3≤1.331 := by
    calc x^3 ≤ (1.1:ℝ)^3 := pow_le_pow_left₀ hx0 hx1 3
      _=_ := by norm_num
  have y3 : y^3≤1.331 := by
    calc y^3 ≤ (1.1:ℝ)^3 := pow_le_pow_left₀ hy0 hy 3
      _=_ := by norm_num
  have xxy : x^2*y≤1.331 := by
    calc x^2*y ≤ (1.1^2:ℝ)*1.1 := mul_le_mul xx hy hy0 (by norm_num)
      _ = _ := by norm_num
  have xyy : x*y^2≤1.331 := by
    calc x*y^2 ≤ (1.1:ℝ)*1.1^2 := mul_le_mul hx1 yy (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hn2 : 0≤x^2+x*y+y^2 := by positivity
  have hn4 : 0≤x^4+x^3*y+x^2*y^2+x*y^3+y^4 := by positivity
  have hc : 0 < -0.1692+25.3851*(x+y)+14.0941*(x^2+x*y+y^2)
    -7.0261*(x^3+x^2*y+x*y^2+y^3)+2.7081*(x^4+x^3*y+x^2*y^2+x*y^3+y^4) := by nlinarith
  have hprod := mul_pos (sub_pos.mpr hxy) hc
  unfold A
  nlinarith only [hprod]

end
#print axioms reference
#print axioms reference_temperature_invariance
#print axioms standard_temperature
#print axioms local_increasing
end PhysicsPilot.Range0351_0400.N0352
