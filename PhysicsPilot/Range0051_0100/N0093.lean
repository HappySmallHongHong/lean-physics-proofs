import Mathlib.Tactic
/-! AAPT PhysicsBowl 2022 Q41, p.9. Ideal closed gas quantity, pressure and absolute temperature change; Celsius converted using exact 273.15 K offset.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=9 -/
namespace PhysicsPilot.Range0051_0100.N0093
theorem volume (p₁ p₂ T₁ T₂ V₁ V₂:ℝ) (hT:0<T₁) (hp:0<p₂) (hT₂:0<T₂)
    (gas:p₁*V₁/T₁=p₂*V₂/T₂) : V₂=p₁*V₁*T₂/(p₂*T₁) := by
  apply (eq_div_iff (show p₂*T₁≠0 by positivity)).2
  field_simp [hT.ne',hT₂.ne'] at gas
  linarith
theorem answer (v:ℝ) (gas:1*2/(27+273.15:ℝ)=0.41*v/(-31+273.15:ℝ)) :
    v= 2*242.15/(0.41*300.15) ∧ 3.9<v ∧ v<4.0 := by
  have h := volume 1 0.41 (27+273.15) (-31+273.15) 2 v (by norm_num) (by norm_num) (by norm_num) gas
  norm_num at h
  rw [h]
  norm_num
#print axioms volume
#print axioms answer
end PhysicsPilot.Range0051_0100.N0093
