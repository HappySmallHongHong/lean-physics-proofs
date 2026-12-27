import Mathlib.Tactic
/-! Sustainability 12 (2020) 261, Eqs.(1),(4),(5), lentil seed water uptake (plus branch).
https://www.mdpi.com/2071-1050/12/1/261
Positive Peleg parameters, elapsed time≥0, moisture gain above initial water content. -/
namespace PhysicsBatch07.PelegLentilHalfUptake
noncomputable def gain (k1 k2 t:ℝ) : ℝ := t/(k1+k2*t)
theorem saturation_gap (k1 k2 t : ℝ) (h1:0<k1) (h2:0<k2) (ht:0≤t) :
    1/k2-gain k1 k2 t=k1/(k2*(k1+k2*t)) ∧ gain k1 k2 t<1/k2 := by
  have hp:0<k1+k2*t := by positivity
  have h : 1/k2-gain k1 k2 t=k1/(k2*(k1+k2*t)) := by
    unfold gain
    field_simp
  refine ⟨h,?_⟩
  have hp' : 0<k1/(k2*(k1+k2*t)) := by positivity
  linarith
theorem monotone_gain (k1 k2 t u : ℝ) (h1:0<k1) (h2:0<k2) (ht:0≤t) (hu:t<u) :
    gain k1 k2 t<gain k1 k2 u := by
  have htpos:0<k1+k2*t:=by positivity
  have hu0:0≤u:=le_trans ht (le_of_lt hu)
  have hupos:0<k1+k2*u:=by positivity
  unfold gain
  apply (div_lt_div_iff₀ htpos hupos).2
  nlinarith [mul_pos h1 (sub_pos.mpr hu)]
theorem half_time (k1 k2 t : ℝ) (h1:0<k1) (h2:0<k2) (ht:0≤t) :
    gain k1 k2 t=1/(2*k2) ↔ t=k1/k2 := by
  have hp:0<k1+k2*t := by positivity
  unfold gain
  rw [div_eq_div_iff (ne_of_gt hp) (by positivity : 2*k2≠0), eq_div_iff (ne_of_gt h2)]
  constructor <;> intro h <;> nlinarith
#print axioms saturation_gap
#print axioms monotone_gain
#print axioms half_time
end PhysicsBatch07.PelegLentilHalfUptake
