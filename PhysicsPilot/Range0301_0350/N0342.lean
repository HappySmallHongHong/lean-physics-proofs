import Mathlib

/- Source: https://strutt.arup.com/help/Building_Acoustics/RTInsert.htm
Equal-area two-surface special case, positive reflectivities below one and no added absorption. -/
namespace PhysicsPilot.Range0301_0350.N0342
noncomputable section

def eyring (k x y : ℝ) := k/(-Real.log ((x+y)/2))
def millington (k x y : ℝ) := k/(-Real.log (Real.sqrt (x*y)))
theorem ordering (k x y : ℝ) (hk : 0<k) (hx : 0<x) (hy : 0<y) (hx1 : x<1) (hy1 : y<1) :
  millington k x y≤eyring k x y := by
  have hp : 0<x*y := by positivity
  have hsq := Real.sq_sqrt (le_of_lt hp)
  have hs := Real.sqrt_nonneg (x*y)
  have hs0 := Real.sqrt_pos.2 hp
  have ha : 0<(x+y)/2 := by positivity
  have ha1 : (x+y)/2<1 := by linarith
  have hgm : Real.sqrt (x*y)≤(x+y)/2 := by
    by_contra! h
    have hmul := mul_pos (sub_pos.mpr h) (show 0<Real.sqrt (x*y)+(x+y)/2 by positivity)
    nlinarith [sq_nonneg (x-y)]
  have hg1 := lt_of_le_of_lt hgm ha1
  have hl := Real.log_le_log hs0 hgm
  have hd1 : 0< -Real.log (Real.sqrt (x*y)) := neg_pos.mpr (Real.log_neg hs0 hg1)
  have hd2 : 0< -Real.log ((x+y)/2) := neg_pos.mpr (Real.log_neg ha ha1)
  unfold millington eyring
  apply (div_le_div_iff₀ hd1 hd2).2
  nlinarith
theorem equal_surfaces (k x : ℝ) (hx : 0<x) : millington k x x=eyring k x x := by
  unfold millington eyring
  rw [show x*x=x^2 by ring,Real.sqrt_sq (le_of_lt hx),show (x+x)/2=x by ring]

end
#print axioms ordering
#print axioms equal_surfaces
end PhysicsPilot.Range0301_0350.N0342
