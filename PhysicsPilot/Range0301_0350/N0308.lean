import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2010.pdf#page=8
2010 AAPT PhysicsBowl Q32–33. Rubber ball vertical rebound with signed incoming velocity, gravity, mean contact force. Classroom only. -/
namespace PhysicsPilot.Range0301_0350.N0308
theorem mean_contact (m g vi vf dt a N : ℝ) (hdt:0<dt)
    (ha:a*dt=vf-vi) (hn:N-m*g=m*a) :
    N=m*(g+(vf-vi)/dt) := by
  have h:a=(vf-vi)/dt:=(eq_div_iff hdt.ne').2 ha
  rw [h] at hn
  nlinarith
theorem source_answer (a N : ℝ) (ha:a*(1/4)=6/10-(-(9/10)))
    (hn:N-2*10=2*a) : a=6 ∧ N=32 := by constructor <;> linarith
#print axioms mean_contact
#print axioms source_answer
end PhysicsPilot.Range0301_0350.N0308
