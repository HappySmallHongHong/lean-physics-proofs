import Mathlib.Tactic
/-! Polymers 14 (2022) 945 Eq.(1), optical band-gap extrapolation for photo-switchable film.
https://www.mdpi.com/2073-4360/14/5/945
Direct-transition exponent 1/2: y=(αE)^2=A²*(E−Eg) for E≥Eg assumed ideal line.
Two exact points recover slope and intercept; no noisy measurement claim. -/
namespace PhysicsBatch07.TaucPolymerBandgap
theorem recover_gap (E1 E2 y1 y2 B Eg : ℝ) (hE:E1≠E2) (hB:B≠0)
    (h1:y1=B*(E1-Eg)) (h2:y2=B*(E2-Eg)) :
    B=(y2-y1)/(E2-E1) ∧ Eg=(E1*y2-E2*y1)/(y2-y1) := by
  have hden:E2-E1≠0:=sub_ne_zero.mpr (Ne.symm hE)
  have hd:y2-y1=B*(E2-E1):=by nlinarith
  have hy:y2-y1≠0:=by rw [hd]; exact mul_ne_zero hB hden
  constructor
  · apply (eq_div_iff hden).2
    linarith
  · apply (eq_div_iff hy).2
    rw [h1,h2]
    ring
theorem squared_transition (E Eg A x : ℝ) (hE:Eg≤E) (h:x=A*Real.sqrt (E-Eg)) :
    x^2=A^2*(E-Eg) := by
  rw [h,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hE)]
#print axioms recover_gap
#print axioms squared_transition
end PhysicsBatch07.TaucPolymerBandgap
