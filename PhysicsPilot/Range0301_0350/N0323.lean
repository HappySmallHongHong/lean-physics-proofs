import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.mdpi.com/1424-8220/9/3/1980
Sensors 9(3)1980 Eq2. Passive surface photometric Minnaert correction with cosine inputs a,b>0; result on log-linear form only, no real image processing procedure. -/
namespace PhysicsPilot.Range0301_0350.N0323
noncomputable def corrected (L a b k : ℝ) := L*b/(a^k*b^k)
theorem multiplicative_form (L a b k : ℝ) (ha:0<a) (hb:0<b) :
    corrected L a b k=L*b/(a*b)^k := by
  unfold corrected
  rw [Real.mul_rpow ha.le hb.le]
theorem endpoint_zero (L a b : ℝ) : corrected L a b 0=L*b := by simp [corrected]
theorem endpoint_one (L a b : ℝ) (ha:0<a) (hb:0<b) : corrected L a b 1=L/a := by
  unfold corrected
  simp only [Real.rpow_one]
  field_simp [ha.ne',hb.ne']
  ring
#print axioms multiplicative_form
#print axioms endpoint_zero
#print axioms endpoint_one
end PhysicsPilot.Range0301_0350.N0323
