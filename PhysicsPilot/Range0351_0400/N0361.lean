import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Hernández-Andrés 1999 Eq3 Table2 lower CCT fit, positive exponential terms. -/
-- Primary source: https://www.ugr.es/~colorimg/pdfs/ao_1999_5703.pdf#page=5
namespace PhysicsPilot.Range0351_0400.N0361
noncomputable section

def cct (n : ℝ) := -949.86315+6253.80338*Real.exp (-n/0.92159)+28.70599*Real.exp (-n/0.20039)+0.00004*Real.exp (-n/0.07125)
def coord (x y : ℝ) := (x-0.3366)/(y-0.1735)
theorem at_zero : cct 0=5332.64626 := by norm_num [cct]
theorem decreasing (x y : ℝ) (h : x<y) : cct y<cct x := by
  have h1 : Real.exp (-y/0.92159)<Real.exp (-x/0.92159) := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) (by norm_num))
  have h2 : Real.exp (-y/0.20039)<Real.exp (-x/0.20039) := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) (by norm_num))
  have h3 : Real.exp (-y/0.07125)<Real.exp (-x/0.07125) := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) (by norm_num))
  unfold cct
  linarith
theorem epicenter_scale (x y s : ℝ) (hy : y≠0.1735) (hs : s≠0) :
  coord (0.3366+s*(x-0.3366)) (0.1735+s*(y-0.1735))=coord x y := by
  unfold coord
  rw [show 0.3366+s*(x-0.3366)-0.3366=s*(x-0.3366) by ring,
      show 0.1735+s*(y-0.1735)-0.1735=s*(y-0.1735) by ring]
  field_simp [hs,sub_ne_zero.mpr hy]
  ring

end
#print axioms at_zero
#print axioms decreasing
#print axioms epicenter_scale
end PhysicsPilot.Range0351_0400.N0361
