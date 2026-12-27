import Mathlib.Tactic
namespace PhysicsPilot.Batch08.HargreavesDailyRange
-- https://www.mdpi.com/3042-5743/32/1/20 Eq2. Fixed mean temperature and radiation.
theorem quadruple_range (Ra T d : ℝ) (_hd : 0≤d) :
    0.0023*Ra*(T+17.8)*Real.sqrt (4*d)=
      2*(0.0023*Ra*(T+17.8)*Real.sqrt d) := by
  rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)), show Real.sqrt (4:ℝ)=2 by norm_num]
  ring
#print axioms quadruple_range
end PhysicsPilot.Batch08.HargreavesDailyRange
