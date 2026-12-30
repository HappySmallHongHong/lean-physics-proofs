import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://doi.org/10.1063/1.1757034
namespace PhysicsPilot.Range0351_0400.N0399
noncomputable section

def h (D beta t : ℝ) := D*(1-t)^beta
def ne (A B D beta t : ℝ) := A-B*t+2*h D beta t/3
def no (A B D beta t : ℝ) := A-B*t-h D beta t/3
theorem average (A B D beta t : ℝ) : (ne A B D beta t+2*no A B D beta t)/3=A-B*t := by
  unfold ne no
  ring
theorem difference (A B D beta t : ℝ) : ne A B D beta t-no A B D beta t=h D beta t := by
  unfold ne no
  ring
theorem positive_difference (A B D beta t : ℝ) (hD : 0<D) (ht : t<1) :
    no A B D beta t<ne A B D beta t := by
  have hh : 0<h D beta t := by unfold h; exact mul_pos hD (Real.rpow_pos_of_pos (by linarith) _)
  linarith [difference A B D beta t]
theorem endpoint (A B D beta : ℝ) (hb : 0<beta) : ne A B D beta 1=no A B D beta 1 := by
  rw [← sub_eq_zero,difference]
  simp [h,Real.zero_rpow (ne_of_gt hb)]
theorem extraordinary_decreasing (A B D beta t u : ℝ) (hB : 0≤B) (hD : 0<D) (hb : 0<beta)
    (hu : u≤1) (htu : t<u) : ne A B D beta u<ne A B D beta t := by
  have hp := Real.rpow_lt_rpow (show 0≤1-u by linarith) (show 1-u<1-t by linarith) hb
  have hh := mul_lt_mul_of_pos_left hp hD
  have ht := mul_le_mul_of_nonneg_left htu.le hB
  unfold ne h
  linarith

end
#print axioms average
#print axioms difference
#print axioms positive_difference
#print axioms endpoint
#print axioms extraordinary_decreasing
end PhysicsPilot.Range0351_0400.N0399
