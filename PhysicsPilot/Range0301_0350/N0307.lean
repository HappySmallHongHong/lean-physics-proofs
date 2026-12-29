import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2010.pdf#page=7
2010 AAPT PhysicsBowl Q31. Horizontal push versus push along a classroom incline, same kinetic and gravitational energy changes. Constant positive force model. -/
namespace PhysicsPilot.Range0301_0350.N0307
theorem push_work_difference (W1 W2 E μ ℓ F s N1 N2 : ℝ)
    (hn:N1=N2+F*s) (hw1:W1=E+μ*N1*ℓ) (hw2:W2=E+μ*N2*ℓ) :
    W1-W2=μ*F*s*ℓ := by rw [hw1,hw2,hn]; ring
theorem horizontal_work_strict (W1 W2 E μ ℓ F s N1 N2 : ℝ)
    (hμ:0<μ) (hl:0<ℓ) (hF:0<F) (hs:0<s)
    (hn:N1=N2+F*s) (hw1:W1=E+μ*N1*ℓ) (hw2:W2=E+μ*N2*ℓ) :
    W2<W1 := by
  have he:=push_work_difference W1 W2 E μ ℓ F s N1 N2 hn hw1 hw2
  have hp:0<μ*F*s*ℓ:=by positivity
  linarith
#print axioms push_work_difference
#print axioms horizontal_work_strict
end PhysicsPilot.Range0301_0350.N0307
