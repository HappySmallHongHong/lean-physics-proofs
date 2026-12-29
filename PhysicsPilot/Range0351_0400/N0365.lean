import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Ideal classroom block and wedge: horizontal COM invariant and conditional vertical descent. -/
-- Primary source: https://aapt.org/programs/physicsbowl/upload/PhysicsBowl_2007.pdf#page=5
namespace PhysicsPilot.Range0351_0400.N0365
noncomputable section

def com (m M xb xw : ℝ) := (m*xb+M*xw)/(m+M)
theorem horizontal_invariance (m M x y X Y : ℝ) (hm : 0<m) (hM : 0<M)
    (hp : m*(X-x)+M*(Y-y)=0) : com m M X Y = com m M x y := by
  unfold com
  rw [div_left_inj' (by positivity : m+M ≠ 0)]
  linarith [hp]
theorem vertical_descent (m M y Y h : ℝ) (hm : 0<m) (hM : 0<M) (hy : Y<y) :
    com m M Y h < com m M y h := by
  unfold com
  exact div_lt_div_of_pos_right (by nlinarith [mul_pos hm (sub_pos.mpr hy)]) (by positivity)
theorem increasing_descent_speed (v a t T : ℝ) (ha : 0<a) (ht : t<T) : v+a*t<v+a*T := by
  nlinarith [mul_pos ha (sub_pos.mpr ht)]

end
#print axioms horizontal_invariance
#print axioms vertical_descent
#print axioms increasing_descent_speed
end PhysicsPilot.Range0351_0400.N0365
