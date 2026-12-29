import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Quan and Fry 1995 empirical refractive index of water at atmospheric pressure, temperature Celsius and wavelength nm. -/
-- Primary source: https://misclab.umeoce.maine.edu/ftp/users/emmanuel/sediment/Tommy/ch_2_ref/QuanandFry1995.pdf#page=3
namespace PhysicsPilot.Range0351_0400.N0353
noncomputable section

def idx (s t w : ℝ) := 1.31405+(0.0001779-0.00000105*t+0.000000016*t^2)*s-0.00000202*t^2+
  (15.868+0.01155*s-0.00423*t)/w-4382/w^2+1145500/w^3
def slope (t w : ℝ) := 0.0001779-0.00000105*t+0.000000016*t^2+0.01155/w
theorem difference (x y t w : ℝ) : idx y t w-idx x t w=(y-x)*slope t w := by
  unfold idx slope
  by_cases hw : w=0
  · simp [hw]; ring
  · field_simp [hw]; ring
theorem slope_positive (t w : ℝ) (ht : t≤30) (hw : 0<w) : 0<slope t w := by
  unfold slope
  have hp : 0<0.01155/w := by positivity
  nlinarith [sq_nonneg t]
theorem increasing_salinity (x y t w : ℝ) (hxy : x<y) (ht : t≤30) (hw : 0<w) :
  idx x t w < idx y t w := by
  have h:=mul_pos (sub_pos.mpr hxy) (slope_positive t w ht hw)
  rw [← difference x y t w] at h
  linarith

end
#print axioms difference
#print axioms slope_positive
#print axioms increasing_salinity
end PhysicsPilot.Range0351_0400.N0353
