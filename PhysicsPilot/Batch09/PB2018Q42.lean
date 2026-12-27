import Mathlib.Tactic
namespace PhysicsPilot.Batch09.PB2018Q42
-- AAPT 2018 Q42 p7: 2 mol ideal gas, isobaric Q2100 J, ΔT36K.
-- Constant molar Cp; compare ideal equipartition values at R=8.314.
-- Gas identity inference only within given ideal model and choices.
theorem heat_capacity (Cp : ℝ) (h : 2*36*Cp=2100) :
    Cp=175/6 ∧
    |Cp-(7/2)*8.314| < |Cp-(5/2)*8.314| ∧
    |Cp-(7/2)*8.314| < |Cp-4*8.314| := by
  have he : Cp=175/6 := by linarith
  rw [he]
  norm_num [abs_of_nonneg]
#print axioms heat_capacity
end PhysicsPilot.Batch09.PB2018Q42
