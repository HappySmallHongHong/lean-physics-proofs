import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! AAPT 2017 Q30 p7: two triangular piecewise-linear accelerations with equal height 10 and duration T, peak times p=.1T and q=.5T. Segment kinematics integrated algebraically (assuming constant jerk on each segment). Equal speeds but different displacements. -/
namespace PhysicsPilot.Range0151_0200.N0168
noncomputable def speed (A T p : ℝ) := A*p/2+A*(T-p)/2
noncomputable def displacement (A T p : ℝ) :=
  A*p^2/6 + (A*p/2)*(T-p) + A*(T-p)^2/3
theorem peak_time (A T p q : ℝ) (hA : 0<A) (hT : 0<T) (hpq : p<q) :
    speed A T p=speed A T q ∧
    displacement A T p-displacement A T q=A*T*(q-p)/6 ∧
    displacement A T q<displacement A T p := by
  have h : displacement A T p-displacement A T q=A*T*(q-p)/6 := by
    unfold displacement; ring
  refine ⟨by unfold speed; ring,h,?_⟩
  have hp : 0<q-p := sub_pos.mpr hpq
  have H : 0<A*T*(q-p)/6 := by positivity
  linarith
theorem source (T : ℝ) (_hT : 0<T) :
    speed 10 T (T/10)=speed 10 T (T/2) ∧
    displacement 10 T (T/10)-displacement 10 T (T/2)=2*T^2/3 := by
  constructor
  · unfold speed; ring
  · unfold displacement; ring
#print axioms peak_time
#print axioms source
end PhysicsPilot.Range0151_0200.N0168
