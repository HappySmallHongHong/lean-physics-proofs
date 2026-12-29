import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Two adjacent odd modes of an ideal open-closed classroom air column. -/
-- Primary source: https://aapt.org/programs/physicsbowl/upload/PhysicsBowl_2007.pdf#page=6
namespace PhysicsPilot.Range0351_0400.N0366
noncomputable section

theorem adjacent_gap (n L U wave : ℝ) (hL : 4*L=(2*n+1)*wave)
    (hU : 4*U=(2*n+3)*wave) : wave=2*(U-L) := by linarith
theorem source_wavelength_frequency (n wave f : ℝ)
    (hL : 4*(39/100:ℝ)=(2*n+1)*wave)
    (hU : 4*(65/100:ℝ)=(2*n+3)*wave) (hv : f*wave=343) :
    wave=13/25 ∧ n=1 ∧ f=8575/13 := by
  have hw := adjacent_gap n (39/100) (65/100) wave hL hU
  have hw' : wave=13/25 := by linarith
  rw [hw'] at hL hv
  exact ⟨hw',by linarith,by linarith⟩

end
#print axioms adjacent_gap
#print axioms source_wavelength_frequency
end PhysicsPilot.Range0351_0400.N0366
