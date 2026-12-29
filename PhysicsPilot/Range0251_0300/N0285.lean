import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2011.pdf#page=9
AAPT PhysicsBowl 2011 Q39 p9, two passive classroom blocks m and m/2.
First velocity east v; second speed 3v; perfectly inelastic combined motion
due south. The nonnegative south speed is determined from Cartesian momentum. -/
namespace PhysicsPilot.Range0251_0300.N0285
theorem joined_speed (m v x y u : ℝ) (hm:0<m) (hv:0<v) (hu:0≤u)
    (hxy:x^2+y^2=9*v^2)
    (hx:m*v+(m/2)*x=0) (hy:(m/2)*y=-(3*m/2)*u) :
    x= -2*v ∧ y= -3*u ∧ u=Real.sqrt 5/3*v := by
  have h1:x= -2*v := by
    apply (mul_left_cancel₀ hm.ne')
    linarith [hx]
  have h2:y= -3*u := by
    apply (mul_left_cancel₀ hm.ne')
    linarith [hy]
  rw [h1,h2] at hxy
  have hs:0≤Real.sqrt 5/3*v := by positivity
  have hsq:(Real.sqrt 5/3*v)^2=5*v^2/9 := by
    rw [mul_pow,div_pow]
    norm_num [Real.sq_sqrt (by norm_num : 0≤(5:ℝ))]
    ring
  refine ⟨h1,h2,?_⟩
  have hu2 : u^2=(Real.sqrt 5/3*v)^2 := by rw [hsq]; nlinarith
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hu2).elim id (fun hn => by linarith)
#print axioms joined_speed
end PhysicsPilot.Range0251_0300.N0285
