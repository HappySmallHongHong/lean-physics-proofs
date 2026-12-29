import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Ideal piecewise classroom velocity graph and position from its signed areas. -/
-- Primary source: https://aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2008_Exam.pdf#page=5
namespace PhysicsPilot.Range0301_0350.N0346
noncomputable section

def pos (t : ℝ) := if t ≤ 3 then 8*t else if t ≤ 6 then 24+8*(t-3)-2*(t-3)^2 else 30-4*(t-6)
theorem nonnegative (t : ℝ) (h0 : 0≤t) (h10 : t≤10) : 0≤pos t := by
  unfold pos
  split_ifs with h3 h6
  · positivity
  · have hp : 0≤(t-3)*(7-t) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · linarith
theorem max_distance (t : ℝ) (h0 : 0≤t) (h10 : t≤10) : |pos t|≤32 ∧ (|pos t|=32 ↔ t=5) := by
  rw [abs_of_nonneg (nonnegative t h0 h10)]
  unfold pos
  split_ifs with h3 h6
  · constructor
    · linarith
    · constructor <;> intro h <;> linarith
  · have he : 24+8*(t-3)-2*(t-3)^2 = 32-2*(t-5)^2 := by ring
    rw [he]
    constructor
    · nlinarith [sq_nonneg (t-5)]
    · constructor
      · intro h
        have hh : (t-5)^2=0 := by nlinarith
        have hz := pow_eq_zero hh
        linarith
      · intro h
        rw [h]
        norm_num
  · constructor
    · linarith
    · constructor <;> intro h <;> linarith
theorem path_and_average :
  |pos 3-pos 0|+|pos 5-pos 3|+|pos 6-pos 5|+|pos 10-pos 6|=50 ∧
  (|pos 3-pos 0|+|pos 5-pos 3|+|pos 6-pos 5|+|pos 10-pos 6|)/10=5 := by norm_num [pos]

end
#print axioms nonnegative
#print axioms max_distance
#print axioms path_and_average
end PhysicsPilot.Range0301_0350.N0346
