import Mathlib.Tactic
/-! 2016 Q36 p8. Ideal straight-track robot and car start together at rest;
accelerations 8.5,5.6m/s², speed caps 15,25m/s. Pure school kinematics. -/
namespace PhysicsPilot.Range0151_0200.N0190
noncomputable def robot (t : ℝ) : ℝ := if t≤30/17 then (17/4)*t^2 else 15*t-225/17
noncomputable def car (t : ℝ) : ℝ := if t≤125/28 then (14/5)*t^2 else 25*t-3125/56
noncomputable def lead (t : ℝ) : ℝ := robot t-car t
theorem exact_max (t : ℝ) (ht : 0≤t) :
    lead t ≤ 225/ (4*(14/5)) - 225/17 := by
  unfold lead robot car
  split_ifs with hr hc hc
  · have hsq : t^2≤(30/17:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0≤t+30/17 by linarith)]
    linarith
  · linarith
  · nlinarith [sq_nonneg (t-75/28)]
  · push_neg at hc
    linarith
theorem attained : lead (75/28)=225/(4*(14/5))-225/17 ∧
    (68/10:ℝ) < lead (75/28) ∧ lead (75/28)<7 := by
  norm_num [lead,robot,car]
#print axioms exact_max
#print axioms attained
end PhysicsPilot.Range0151_0200.N0190
