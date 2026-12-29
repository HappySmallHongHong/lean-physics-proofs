import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Symbolic Shomate coefficient functions and differential consistency in normalized positive temperature. -/
-- Primary source: https://webbook.nist.gov/cgi/cbook.cgi?Name=water&cTC=on&cTG=on
namespace PhysicsPilot.Range0351_0400.N0374
noncomputable section

def cp (A B C D E t : ℝ) := A+B*t+C*t^2+D*t^3+E/t^2
def enthalpy (A B C D E K t : ℝ) := A*t+B*t^2/2+C*t^3/3+D*t^4/4-E/t+K
def entropy (A B C D E G t : ℝ) := A*Real.log t+B*t+C*t^2/2+D*t^3/3-E/(2*t^2)+G
theorem enthalpy_derivative (A B C D E K t : ℝ) (ht : 0<t) :
    HasDerivAt (enthalpy A B C D E K) (cp A B C D E t) t := by
  unfold enthalpy cp
  have h := (((((hasDerivAt_id t).const_mul A).add (((hasDerivAt_id t).pow 2).const_mul B |>.div_const 2)).add (((hasDerivAt_id t).pow 3).const_mul C |>.div_const 3)).add (((hasDerivAt_id t).pow 4).const_mul D |>.div_const 4)).sub ((hasDerivAt_const t E).div (hasDerivAt_id t) (ne_of_gt ht))
  convert h.add_const K using 1
  simp
  field_simp [ne_of_gt ht]
  ring
theorem entropy_derivative (A B C D E G t : ℝ) (ht : 0<t) :
    HasDerivAt (entropy A B C D E G) (cp A B C D E t/t) t := by
  unfold entropy cp
  have h := (((((Real.hasDerivAt_log (ne_of_gt ht)).const_mul A).add ((hasDerivAt_id t).const_mul B)).add (((hasDerivAt_id t).pow 2).const_mul C |>.div_const 2)).add (((hasDerivAt_id t).pow 3).const_mul D |>.div_const 3)).sub ((hasDerivAt_const t E).div (((hasDerivAt_id t).pow 2).const_mul 2) (by positivity))
  convert h.add_const G using 1
  simp
  field_simp [ne_of_gt ht]
  ring
theorem differential_consistency (A B C D E K G t : ℝ) (ht : 0<t) :
  deriv (enthalpy A B C D E K) t=t*deriv (entropy A B C D E G) t := by
  rw [(enthalpy_derivative A B C D E K t ht).deriv,(entropy_derivative A B C D E G t ht).deriv]
  field_simp [ne_of_gt ht]

end
#print axioms enthalpy_derivative
#print axioms entropy_derivative
#print axioms differential_consistency
end PhysicsPilot.Range0351_0400.N0374
