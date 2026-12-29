import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/2305-6304/13/8/686
Toxics 13(8)686 Eq3 kinetic Elovich log(1+αβt)/β and https://www.mdpi.com/1420-3049/25/4/918 Eq22 approximate large αβt. The latter article prints Eq21 with time in the exponential, which would yield α(1−exp(−βt))/β from q(0)=0, not Eq22; the present theorem uses only the exact logarithm in Toxics Eq3 and the approximation in Molecules Eq22. Abstract positive coefficients and mathematical approximation error only; no chemical or environmental process instruction. -/
namespace PhysicsPilot.Range0251_0300.N0256
noncomputable def exactQ (a b t : ℝ) := Real.log (1+a*b*t)/b
noncomputable def approximateQ (a b t : ℝ) := Real.log (a*b*t)/b
theorem error_identity (a b t : ℝ) (ha:0<a) (hb:0<b) (ht:0<t) :
    exactQ a b t-approximateQ a b t=Real.log (1+1/(a*b*t))/b := by
  have hz:0<a*b*t := by positivity
  have hp:0<1+a*b*t := by positivity
  unfold exactQ approximateQ
  rw [← sub_div,← Real.log_div hp.ne' hz.ne']
  congr 2
  field_simp [hz.ne']; ring
theorem error_bounds (a b t : ℝ) (ha:0<a) (hb:0<b) (ht:0<t) :
    0<exactQ a b t-approximateQ a b t ∧
    exactQ a b t-approximateQ a b t < 1/(a*b^2*t) := by
  rw [error_identity a b t ha hb ht]
  have hz:0<a*b*t := by positivity
  have hp:1<1+1/(a*b*t) := by
    have h:0<1/(a*b*t) := by positivity
    linarith
  constructor
  · exact div_pos (Real.log_pos hp) hb
  · have he := Real.log_lt_sub_one_of_pos (by linarith : 0<1+1/(a*b*t)) (ne_of_gt hp)
    calc
      Real.log (1+1/(a*b*t))/b < ((1+1/(a*b*t))-1)/b := div_lt_div_of_pos_right he hb
      _ = 1/(a*b^2*t) := by field_simp [ha.ne',hb.ne',ht.ne']; ring
#print axioms error_identity
#print axioms error_bounds
end PhysicsPilot.Range0251_0300.N0256
