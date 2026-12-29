import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Normalized IAPWS water surface-tension curve mathematical branch only. -/
-- Primary source: https://iapws.org/public/documents/CH-L9/Surf-H2O-2014.pdf#page=3
namespace PhysicsPilot.Range0351_0400.N0373
noncomputable section

def curve (t : ℝ) := 235.8*t^(1.256:ℝ)*(1-0.625*t)
theorem endpoint : curve 0=0 := by norm_num [curve,Real.zero_rpow]
theorem positive (t : ℝ) (ht : 0<t) (hmax : t≤0.7) : 0<curve t := by
  unfold curve
  have h1 : 0<1-0.625*t := by linarith
  positivity
theorem derivative (t : ℝ) (ht : 0<t) : HasDerivAt curve
    (235.8*t^(0.256:ℝ)*(1.256-1.41*t)) t := by
  unfold curve
  have h1 := ((hasDerivAt_id t).rpow_const (p := (1.256:ℝ)) (Or.inl (ne_of_gt ht))).const_mul (235.8:ℝ)
  have h2 := ((hasDerivAt_id t).const_mul (0.625:ℝ)).const_sub (1:ℝ)
  convert h1.mul h2 using 1
  simp only [id_eq]
  have he : (1.256:ℝ)-1=0.256 := by norm_num
  rw [he]
  have hh : t^(1.256:ℝ)=t^(0.256:ℝ)*t := by
    rw [show (1.256:ℝ)=0.256+1 by norm_num,Real.rpow_add ht,Real.rpow_one]
  rw [hh]
  ring
theorem derivative_positive (t : ℝ) (ht : 0<t) (hmax : t≤0.7) : 0<deriv curve t := by
  rw [(derivative t ht).deriv]
  have h : 0<(1.256:ℝ)-1.41*t := by linarith
  positivity

end
#print axioms endpoint
#print axioms positive
#print axioms derivative
#print axioms derivative_positive
end PhysicsPilot.Range0351_0400.N0373
