import Mathlib.Tactic
namespace PhysicsPilot.Batch08.PB2019Q40
-- AAPT 2019 Q40 p8: ideal expansion; initial volume 0.1 cm³,
-- cross section 0.012 mm². No glass expansion.
theorem rise (h : ℝ) (he : 0.012*h=0.100*1000*0.00018*30) : h=45 := by linarith
#print axioms rise
end PhysicsPilot.Batch08.PB2019Q40
