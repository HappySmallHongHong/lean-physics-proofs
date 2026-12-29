import Mathlib.Tactic
/-! AAPT PhysicsBowl 2021 Q37 p.8: two equal resistors in series parallel to one of
same resistance. Each power rating P; ideal voltage source and DC ohmic model.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=8
Formalized normalized standalone branch dissipation q=V²/R and per-series-device q/4. -/
namespace PhysicsPilot.Range0101_0150.N0113
noncomputable def networkPower (R V : ℝ) : ℝ := V^2/R+2*(V^2/(4*R))
theorem maximum (R V P : ℝ) (_hR : 0<R)
    (single : V^2/R≤P) : networkPower R V≤3*P/2 := by
  unfold networkPower
  have h : V^2/(4*R)=V^2/R/4 := by ring
  rw [h]
  linarith
theorem attainment (R P : ℝ) (hR:0<R) (hP:0<P) :
    ∃ V:ℝ, 0<V ∧ V^2/R=P ∧ V^2/(4*R)≤P ∧ networkPower R V=3*P/2 := by
  refine ⟨Real.sqrt (P*R), Real.sqrt_pos.2 (by positivity), ?_, ?_, ?_⟩
  all_goals try rw [Real.sq_sqrt (by positivity : 0≤P*R)]
  · field_simp
  · have h : (P*R)/(4*R)=P/4 := by field_simp; ring
    rw [h]; linarith
  · unfold networkPower
    rw [Real.sq_sqrt (by positivity : 0≤P*R)]
    field_simp; ring
#print axioms maximum
#print axioms attainment
end PhysicsPilot.Range0101_0150.N0113
