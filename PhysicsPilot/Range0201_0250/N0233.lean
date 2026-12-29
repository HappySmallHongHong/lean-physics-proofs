import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- AAPT 2014 Q16-17, signed cart motion cm and seconds; source never stipulates constant acceleration. -/
namespace PhysicsPilot.Range0201_0250.N0233

theorem averages_and_nonuniform (v a : ℝ) (hv : 5*v = -10)
    (ha : 5*a = -40-60) :
    v = -2 ∧ a = -20 ∧ (60+(-40))/2*5 ≠ (-10:ℝ) := by
  constructor
  · linarith
  constructor
  · linarith
  · norm_num
noncomputable def pos (t : ℝ) := 60*t-(86/5)*t^2+(24/25)*t^3
noncomputable def vel (t : ℝ) := 60-(172/5)*t+(72/25)*t^2
theorem explicit_motion_witness :
    pos 0 = 0 ∧ pos 5 = -10 ∧ vel 0 = 60 ∧ vel 5 = -40 := by
  norm_num [pos,vel]
theorem velocity_derivative (t:ℝ) : HasDerivAt pos (vel t) t := by
  unfold pos vel
  have h1 := (hasDerivAt_id t).const_mul (60:ℝ)
  have h2 := ((hasDerivAt_id t).pow 2).const_mul (86/5:ℝ)
  have h3 := ((hasDerivAt_id t).pow 3).const_mul (24/25:ℝ)
  convert (h1.sub h2).add h3 using 1
  simp only [id_eq]
  ring
#print axioms velocity_derivative
#print axioms averages_and_nonuniform
#print axioms explicit_motion_witness

end PhysicsPilot.Range0201_0250.N0233
