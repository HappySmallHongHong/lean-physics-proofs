import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.mdpi.com/2072-4292/5/10/4735
Remote Sensing 5(10)4735 Eq18 clear-sky empirical downward longwave law,
temperature T measured K, vapor pressure e measured kPa (10e conversion).
Abstract climate observation only. -/
namespace PhysicsPilot.Range0251_0300.N0289
noncomputable def radiation (sigma e T : ℝ) :=
  (124/100)*((10*e/T)^(1/7:ℝ))*sigma*T^4
theorem power_separation (sigma e T : ℝ) (he:0<e) (hT:0<T) :
    radiation sigma e T=(124/100)*sigma*(10*e)^(1/7:ℝ)*T^(27/7:ℝ) := by
  unfold radiation
  rw [Real.div_rpow (by positivity : 0≤10*e) hT.le]
  rw [← Real.rpow_natCast T 4]
  rw [show (27/7:ℝ)=4-1/7 by norm_num,Real.rpow_sub hT]
  ring
theorem temperature_order (sigma e T U : ℝ) (hs:0<sigma) (he:0<e)
    (hT:0<T) (hTU:T<U) : radiation sigma e T<radiation sigma e U := by
  rw [power_separation sigma e T he hT,power_separation sigma e U he (lt_trans hT hTU)]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hT.le hTU (by norm_num)) (by positivity)
#print axioms power_separation
#print axioms temperature_order
end PhysicsPilot.Range0251_0300.N0289
