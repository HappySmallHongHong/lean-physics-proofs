import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
/- Source: https://www.mdpi.com/2076-3417/10/9/3322
Applied Sciences 10(9)3322 Eq6 Yeoh cubic invariant energy. In ideal simple
shear with I1−3=g², mathematical substitution gives this polynomial. Positive
first and nonnegative other coefficients are extra assumptions, not a claim
for every material. No structural or equipment recommendations. -/
namespace PhysicsPilot.Range0251_0300.N0288
def W (a b c g : ℝ) := a*g^2+b*g^4+c*g^6
theorem even (a b c g : ℝ) : W a b c (-g)=W a b c g := by unfold W; ring
theorem derivative (a b c g : ℝ) :
    HasDerivAt (W a b c) (2*a*g+4*b*g^3+6*c*g^5) g := by
  unfold W
  have h1:=((hasDerivAt_id g).pow 2).const_mul a
  have h2:=((hasDerivAt_id g).pow 4).const_mul b
  have h3:=((hasDerivAt_id g).pow 6).const_mul c
  convert (h1.add h2).add h3 using 1
  simp
  ring
theorem slope_positive (a b c g : ℝ) (ha:0<a) (hb:0≤b) (hc:0≤c) (hg:0<g) :
    0<2*a*g+4*b*g^3+6*c*g^5 := by positivity
theorem tangent_increasing (a b c u v : ℝ) (ha:0<a) (hb:0≤b) (hc:0≤c)
    (hu:0≤u) (huv:u<v) :
    2*a*u+4*b*u^3+6*c*u^5<2*a*v+4*b*v^3+6*c*v^5 := by
  have h1:=mul_lt_mul_of_pos_left huv (by positivity : 0<2*a)
  have h3:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv.le 3) (by positivity : 0≤4*b)
  have h5:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv.le 5) (by positivity : 0≤6*c)
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le h1 h3) h5
#print axioms even
#print axioms derivative
#print axioms slope_positive
#print axioms tangent_increasing
end PhysicsPilot.Range0251_0300.N0288
