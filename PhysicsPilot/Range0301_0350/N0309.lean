import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2010.pdf#page=9
2010 AAPT PhysicsBowl Q38. Toy particles with constant acceleration and shared initial position; same terminal speed. Pure kinematic algebra. -/
namespace PhysicsPilot.Range0301_0350.N0309
theorem distance_ratio (v a T s1 s2 : ℝ) (hv:0<v) (_ha:0<a) (ht:0<T)
    (h:2*v+a*T/2=v+a*T) (h1:s1=2*v*T+a*T^2/4)
    (h2:s2=v*T+a*T^2/2) : s2/s1=4/5 := by
  have hrel:a*T=2*v:=by linarith
  have he:a*T^2=2*v*T:=by calc
    a*T^2 = (a*T)*T := by ring
    _=2*v*T:=by rw [hrel]
  rw [he] at h1 h2
  have hs:0<s1:=by nlinarith [mul_pos hv ht]
  apply (div_eq_iff hs.ne').2
  nlinarith [mul_pos hv ht]
theorem time (v a T : ℝ) (ha:0<a) (h:2*v+a*T/2=v+a*T) : T=2*v/a := by
  apply (eq_div_iff ha.ne').2
  nlinarith
#print axioms distance_ratio
#print axioms time
end PhysicsPilot.Range0301_0350.N0309
