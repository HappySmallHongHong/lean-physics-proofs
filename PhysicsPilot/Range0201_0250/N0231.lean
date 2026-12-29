import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- AAPT 2014 Q10, classroom electrostatic Coulomb components for symmetric opposite charges, SI. No general field law derived. -/
namespace PhysicsPilot.Range0201_0250.N0231

theorem transverse_sum (a d Q k r : ℝ) (ha : 0 < a) (hQ : 0 < Q)
    (hk : 0 < k) (hr : 0 < r) (_hr2 : r^2 = a^2+d^2) :
    k*Q*(-a)/r^3 + k*(-Q)*a/r^3 < 0 ∧
    k*Q*d/r^3 + k*(-Q)*d/r^3 = 0 := by
  constructor
  · have h : 0 < k*Q*a/r^3 := by positivity
    convert neg_lt_zero.mpr (add_pos h h) using 1
    ring
  · ring
theorem zero_potential_nonzero_field (a d Q k r : ℝ) (ha:0<a) (hQ:0<Q)
    (hk:0<k) (hr:0<r) (hd:r^2=a^2+d^2) :
    k*Q/r+k*(-Q)/r=0 ∧
    k*Q*(-a)/r^3+k*(-Q)*a/r^3<0 ∧
    k*Q*d/r^3+k*(-Q)*d/r^3=0 := by
  exact ⟨by ring, transverse_sum a d Q k r ha hQ hk hr hd⟩
#print axioms zero_potential_nonzero_field
#print axioms transverse_sum

end PhysicsPilot.Range0201_0250.N0231
