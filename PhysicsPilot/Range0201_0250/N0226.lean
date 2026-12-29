import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Foods 15 (2026) 1460 Eq8, Carreau–Yasuda normalized viscosity. A fixed positive parameter slice a=2, n=1/2, exponent −1/4; not experimental fit values. -/
namespace PhysicsPilot.Range0201_0250.N0226

noncomputable def normalized (x : ℝ) := (1+x^2) ^ (-(1/4):ℝ)
theorem half_gap_iff (x : ℝ) (_hx:0<x) :
    normalized x=1/2 ↔ x^2=15 := by
  have hp : 0 < 1+x^2 := by positivity
  unfold normalized
  constructor
  · intro h
    have h1 := congrArg (fun y : ℝ => y ^ (4:ℝ)) h
    change ((1+x^2) ^ (-(1/4):ℝ))^(4:ℝ) = (1/2:ℝ)^(4:ℝ) at h1
    rw [← Real.rpow_mul hp.le] at h1
    norm_num at h1
    rw [Real.rpow_neg_one] at h1
    field_simp [ne_of_gt hp] at h1
    nlinarith
  · intro h
    rw [h]
    have h4 : (16:ℝ) = (2:ℝ) ^ (4:ℝ) := by norm_num
    rw [show (1:ℝ)+15=16 by norm_num,h4,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    norm_num [Real.rpow_neg_one]
#print axioms half_gap_iff

end PhysicsPilot.Range0201_0250.N0226
