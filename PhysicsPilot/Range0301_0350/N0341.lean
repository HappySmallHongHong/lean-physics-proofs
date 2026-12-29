import Mathlib

/- Source: https://strutt.arup.com/help/Building_Acoustics/RTInsert.htm
Arau and Fitzroy directional predictions, equal area weights and positive same directional times. -/
namespace PhysicsPilot.Range0301_0350.N0341
noncomputable section

def arau (x y z : ℝ) := (x*y*z)^ (1/3 : ℝ)
def fitzroy (x y z : ℝ) := (x+y+z)/3
theorem comparison (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
  arau x y z≤fitzroy x y z := by
  have h := Real.geom_mean_le_arith_mean3_weighted (by norm_num : (0:ℝ)≤1/3)
    (by norm_num : (0:ℝ)≤1/3) (by norm_num : (0:ℝ)≤1/3) hx hy hz (by norm_num)
  rw [← Real.mul_rpow hx hy,← Real.mul_rpow (mul_nonneg hx hy) hz] at h
  unfold arau fitzroy
  nlinarith
theorem equality_uniform (x : ℝ) (hx : 0<x) : arau x x x=fitzroy x x x := by
  unfold arau fitzroy
  rw [show x*x*x=x^3 by ring,← Real.rpow_natCast,← Real.rpow_mul (le_of_lt hx)]
  norm_num
  ring
theorem example_strict : arau 1 1 8<fitzroy 1 1 8 := by
  have h : (8:ℝ)^(1/3:ℝ)=2 := by
    rw [show (8:ℝ)=2^3 by norm_num,← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    norm_num
  unfold arau fitzroy
  norm_num [h]

end
#print axioms comparison
#print axioms equality_uniform
#print axioms example_strict
end PhysicsPilot.Range0301_0350.N0341
