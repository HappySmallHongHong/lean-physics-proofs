import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
/- Source: https://www.mdpi.com/1424-8220/16/6/807
Sensors 16(6)807 Eq1 Brown radial polynomial; single-coordinate radial
special case k1,k2≥0 and r≥0. Pure mathematics of ordinary photo image
deformation, not camera calibration, tracking or equipment design. -/
namespace PhysicsPilot.Range0251_0300.N0295
def radial (a b r : ℝ) := r*(1+a*r^2+b*r^4)
theorem slope (a b r : ℝ) : HasDerivAt (radial a b) (1+3*a*r^2+5*b*r^4) r := by
  unfold radial
  have h1:=((hasDerivAt_id r).pow 2).const_mul a
  have h2:=((hasDerivAt_id r).pow 4).const_mul b
  have hd:HasDerivAt (fun x:ℝ=>1+a*x^2+b*x^4) (2*a*r+4*b*r^3) r := by
    convert ((hasDerivAt_const r (1:ℝ)).add h1).add h2 using 1
    simp
    ring
  convert (hasDerivAt_id r).mul hd using 1
  simp
  ring
theorem strict_monotone_radius (a b r s : ℝ) (ha:0≤a) (hb:0≤b) (hr:0≤r) (hrs:r<s) :
    radial a b r<radial a b s := by
  have h3:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs.le 3) ha
  have h5:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs.le 5) hb
  unfold radial
  nlinarith [h3,h5,hrs]
theorem negative_cubic_counterexample (a : ℝ) (ha:a=-1) :
    radial a 0 0=radial a 0 1 := by norm_num [radial,ha]
#print axioms slope
#print axioms strict_monotone_radius
#print axioms negative_cubic_counterexample
end PhysicsPilot.Range0251_0300.N0295
