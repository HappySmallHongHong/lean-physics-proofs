import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! Sensors 19(21)4758 Eq1, spherical cap imaging (neglect gravity), h/r>0. Angle/2=arctan(h/r); for fixed radius, larger normalized heights give larger contact angle. Derive dimensionless ratio and scale invariance, no general drop shape validation. -/
namespace PhysicsPilot.Batch10.SessileDropHalfAngle
noncomputable def theta (h r : ℝ) := 2*Real.arctan (h/r)
theorem geometry (h r k : ℝ) (hh : 0<h) (hr : 0<r) (hk : 0<k) :
    theta (k*h) (k*r)=theta h r ∧ 0<theta h r ∧ theta h r<Real.pi ∧
    Real.tan (theta h r/2)=h/r := by
  have hrat : k*h/(k*r)=h/r := by field_simp; ring
  unfold theta
  rw [hrat]
  have hp : 0<h/r := by positivity
  have ha := Real.arctan_lt_pi_div_two (h/r)
  have hpos : 0<Real.arctan (h/r) := by
    simpa using Real.arctan_lt_arctan hp
  refine ⟨rfl,by linarith,by linarith,?_⟩
  rw [show 2*Real.arctan (h/r)/2=Real.arctan (h/r) by ring,Real.tan_arctan]
#print axioms geometry
end PhysicsPilot.Batch10.SessileDropHalfAngle
