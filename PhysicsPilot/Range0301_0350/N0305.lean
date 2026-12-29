import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2010.pdf#page=7
2010 AAPT PhysicsBowl Q27. Ideal linear battery internal-resistance and rheostat model, positive fixed parameters; no equipment advice. -/
namespace PhysicsPilot.Range0301_0350.N0305
noncomputable def voltage (E r R : ℝ) := E*R/(R+r)
noncomputable def current (E r R : ℝ) := E/(R+r)
theorem voltage_increases (E r x y : ℝ) (hE:0<E) (hr:0<r) (hx:0≤x) (hxy:x<y) :
    voltage E r x < voltage E r y := by
  unfold voltage
  have hp:0<x+r:=by linarith
  have hq:0<y+r:=by linarith
  apply (div_lt_div_iff₀ hp hq).2
  nlinarith [mul_pos hE (mul_pos hr (sub_pos.mpr hxy))]
theorem current_decreases (E r x y : ℝ) (hE:0<E) (hr:0<r) (hx:0≤x) (hxy:x<y) :
    current E r y < current E r x := by
  unfold current
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_pos hE (sub_pos.mpr hxy)]
#print axioms voltage_increases
#print axioms current_decreases
end PhysicsPilot.Range0301_0350.N0305
