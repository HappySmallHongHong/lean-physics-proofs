import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- McDonald CMC lightness weighting only; rounded branches kept literal. -/
-- Primary source: https://www.aatcc.org/wp-content/uploads/2020/11/Color-DE-CMC-McDonald-TCC-20-6-p31-36-June-1988-Hauser.pdf#page=4
namespace PhysicsPilot.Range0351_0400.N0372
noncomputable section

def upper (L : ℝ) := 0.040975*L/(1+0.01765*L)
def weight (L : ℝ) := if L<16 then 0.511 else upper L
theorem upper_increasing (x y : ℝ) (hx : 16≤x) (hxy : x<y) : upper x<upper y := by
  unfold upper
  have h1 : 0<1+0.01765*x := by linarith
  have h2 : 0<1+0.01765*y := by linarith
  apply (div_lt_div_iff₀ h1 h2).mpr
  nlinarith
theorem join_value : weight 16=1639/3206 := by
  unfold weight upper
  norm_num
theorem rounded_join : weight 16≠0.511 := by
  unfold weight upper
  norm_num
theorem bounds (L : ℝ) : 0<weight L ∧ weight L<3 := by
  unfold weight
  split_ifs with h
  · norm_num
  · unfold upper
    have hpos : 0<L := by linarith
    constructor
    · positivity
    · apply (div_lt_iff₀ (by positivity : 0<1+0.01765*L)).mpr
      linarith

end
#print axioms upper_increasing
#print axioms join_value
#print axioms rounded_join
#print axioms bounds
end PhysicsPilot.Range0351_0400.N0372
