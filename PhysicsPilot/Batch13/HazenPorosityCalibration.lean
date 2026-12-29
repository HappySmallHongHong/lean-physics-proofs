import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Water 16 (2024) 1854 Eqs5–6, paired Hazen formulae. Fixed positive common prefactor and source units; empirical domain only. No validation of soil properties. -/
namespace PhysicsBatch13.HazenPorosityCalibration

noncomputable def base (C d : ℝ) := C*d^2
noncomputable def modified (A n d : ℝ) := A*(1+10*(n-0.26))*d^2
theorem equal_prediction_iff (A C d n : ℝ) (hA:0<A) (_hC:0<C) (hd:0<d) :
    modified A n d = base C d ↔ n=0.16+C/(10*A) := by
  have hn : 10*A ≠ 0 := by positivity
  have hdd : d^2 ≠ 0 := by positivity
  unfold modified base
  constructor
  · intro h
    have he : d^2*(A*(1+10*(n-0.26))-C)=0 := by nlinarith
    have h' := (mul_eq_zero.mp he).resolve_left hdd
    have hfrac : n-0.16=C/(10*A) := (eq_div_iff hn).mpr (by nlinarith)
    linarith
  · intro h
    rw [h]
    field_simp [hn,ne_of_gt hA]
    ring
theorem positive_prediction_iff (A n d : ℝ) (hA:0<A) (hd:0<d) :
    0<modified A n d ↔ 0.16<n := by
  unfold modified
  have hdd : 0<d^2 := by positivity
  constructor
  · intro h
    have h1 := (mul_pos_iff_of_pos_right hdd).mp h
    have h2 := (mul_pos_iff_of_pos_left hA).mp h1
    linarith
  · intro h
    exact mul_pos (mul_pos hA (by linarith)) hdd
#print axioms equal_prediction_iff
#print axioms positive_prediction_iff

end PhysicsBatch13.HazenPorosityCalibration
