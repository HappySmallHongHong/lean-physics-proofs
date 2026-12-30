import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://www.itu.int/dms_pubrec/itu-r/rec/bt/R-REC-BT.2020-2-201510-I!!PDF-E.pdf#page=6
namespace PhysicsPilot.Range0351_0400.N0395
noncomputable section

-- Exact algebraic implications of ideal continuity and slope match equations.
def lo (x : ℝ) := 4.5*x
def hi (a x : ℝ) := a*x^(0.45:ℝ)-a+1
theorem matching_parameters (a b : ℝ) (hb : 0<b)
    (hv : lo b=hi a b) (hd : 4.5=0.45*a*b^(-0.55:ℝ)) :
    a*b^(0.45:ℝ)=10*b ∧ a=1+5.5*b := by
  have hpow : b^(-0.55:ℝ)*b=b^(0.45:ℝ) := by
    calc
      b^(-0.55:ℝ)*b = b^(-0.55:ℝ)*b^(1:ℝ) := by rw [Real.rpow_one]
      _ = b^((-0.55:ℝ)+1) := (Real.rpow_add hb _ _).symm
      _ = b^(0.45:ℝ) := by congr 1; norm_num
  have hmul := congrArg (fun x : ℝ => x*b) hd
  have he : 0.45*a*b^(-0.55:ℝ)*b=0.45*(a*b^(0.45:ℝ)) := by rw [← hpow]; ring
  change 4.5*b=0.45*a*b^(-0.55:ℝ)*b at hmul
  rw [he] at hmul
  have h1 : a*b^(0.45:ℝ)=10*b := by linarith
  unfold lo hi at hv
  exact ⟨h1,by linarith⟩
theorem matching_converse (a b : ℝ) (hb : 0<b)
    (h1 : a*b^(0.45:ℝ)=10*b) (h2 : a=1+5.5*b) :
    lo b=hi a b ∧ (4.5=0.45*a*b^(-0.55:ℝ)) := by
  constructor
  · unfold lo hi
    linarith
  · have hpow : b^(-0.55:ℝ)*b=b^(0.45:ℝ) := by
      calc
        b^(-0.55:ℝ)*b = b^(-0.55:ℝ)*b^(1:ℝ) := by rw [Real.rpow_one]
        _ = b^((-0.55:ℝ)+1) := (Real.rpow_add hb _ _).symm
        _ = b^(0.45:ℝ) := by congr 1; norm_num
    apply (mul_left_cancel₀ (ne_of_gt hb))
    have he : b*(0.45*a*b^(-0.55:ℝ))=0.45*(a*b^(0.45:ℝ)) := by rw [← hpow]; ring
    rw [he,h1]
    ring

end
#print axioms matching_parameters
#print axioms matching_converse
end PhysicsPilot.Range0351_0400.N0395
