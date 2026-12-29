import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- AAPT 2014 Q49 uniform classroom disk on floor, initial translation zero, friction positive, no-slip onset (linear/angular acceleration model). -/
namespace PhysicsPilot.Range0201_0250.N0239

theorem rolling_onset (g mu r w t wf v : ℝ)
    (hg : 0 < g) (hm : 0 < mu) (hr : 0 < r) (hw : 0 < w)
    (hv : v = mu*g*t) (hrot : r*wf = r*w-2*mu*g*t)
    (hroll : v = r*wf) :
    wf = w/3 ∧ t = r*w/(3*mu*g) ∧ 0 < wf := by
  have hmul : r*(3*wf-w)=0 := by nlinarith
  have hwf : wf=w/3 := by
    rcases mul_eq_zero.mp hmul with h | h
    · exact (ne_of_gt hr h).elim
    · linarith
  refine ⟨hwf, ?_, by linarith⟩
  apply (eq_div_iff (show 3*mu*g ≠ 0 by positivity)).mpr
  rw [hwf] at hroll
  rw [hv] at hroll
  nlinarith
#print axioms rolling_onset

end PhysicsPilot.Range0201_0250.N0239
