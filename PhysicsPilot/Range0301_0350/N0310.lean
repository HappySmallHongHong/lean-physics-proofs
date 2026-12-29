import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2010.pdf#page=11
2010 AAPT PhysicsBowl Q49. Ideal monatomic gas classroom rectangle A(P,V), B(2P,V), C(2P,3V/2), D(P,3V/2). No apparatus. -/
namespace PhysicsPilot.Range0301_0350.N0310
noncomputable def work (P V : ℝ) := (2*P-P)*(3*V/2-V)
noncomputable def heatAbsorbed (P V : ℝ) := (3/2:ℝ)*(2*P*V-P*V)+(5/2:ℝ)*(2*P*(3*V/2-V))
theorem heat_exact (P V : ℝ) : heatAbsorbed P V=4*P*V := by unfold heatAbsorbed; ring
theorem efficiency (P V : ℝ) (hp:0<P) (hv:0<V) : work P V/heatAbsorbed P V=1/8 := by
  rw [heat_exact]
  unfold work
  field_simp [hp.ne',hv.ne']
  ring
#print axioms heat_exact
#print axioms efficiency
end PhysicsPilot.Range0301_0350.N0310
