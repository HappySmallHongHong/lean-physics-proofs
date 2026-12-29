import Mathlib.Tactic
/-! AAPT 2023 PhysicsBowl Q29 p.6. Ideal measurement: falling particles
of mass 0.1kg from rest through1.6m, collision count441/min, perfectly elastic
rebound from a stationary pan; mean impulse on balance per unit time,
converted to equivalent mass. Ignore transient pan motion and accumulation.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=6 -/
namespace PhysicsPilot.Range0051_0100.N0071
theorem reading (v J F M:ℝ) (hv:0≤v) (hfall:v^2=2*10*1.6)
    (hJ:J=2*(1/10)*v) (hF:F=J*(441/60)) (hM:F=10*M) :
    M=(147/1000)*v ∧ 0.825<M ∧ M<0.835 := by
  have hx:M=(147/1000)*v := by linarith
  have hlo:5.65<v := by
    by_contra! h
    have hh:=pow_le_pow_left₀ hv h 2
    nlinarith
  have hhi:v<5.67 := by
    by_contra! h
    have hh:=pow_le_pow_left₀ (show (0:ℝ)≤5.67 by norm_num) h 2
    nlinarith
  exact ⟨hx,by linarith,by linarith⟩
#print axioms reading
end PhysicsPilot.Range0051_0100.N0071
