import Mathlib.Tactic
namespace PhysicsPilot.Batch08.KozenyCarmanGrain
-- https://www.mdpi.com/2076-3417/11/5/2099 Eqs2,3. Fixed fluid factors.
theorem grain_squared (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    (((x+y)/2)*Real.sqrt (x/y))^2=((x+y)^2/4)*(x/y) := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring
theorem grain_scale (x y c : ℝ) (hc : c≠0) (hy : y≠0) :
    ((c*x+c*y)^2/4)*(c*x/(c*y)) = c^2*(((x+y)^2/4)*(x/y)) := by
  field_simp
  ring
#print axioms grain_squared
#print axioms grain_scale
end PhysicsPilot.Batch08.KozenyCarmanGrain
