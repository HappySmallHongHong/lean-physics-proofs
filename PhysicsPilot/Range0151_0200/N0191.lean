import Mathlib.Tactic
/-! 2016 Q37–38 p9. Observed one wavelength in air vs two in submerged case;
fixed frequency and string density, cube 8kg, g10, water1000kg/m³. Static
force balance and wave-speed squared law, not empirical hydrodynamics. -/
namespace PhysicsPilot.Range0151_0200.N0191
theorem coupled (mu va vw Ta Tw side : ℝ) (_hmu : 0<mu) (hs : 0<side)
    (hv : vw=va/2) (ha : Ta=mu*va^2) (hw : Tw=mu*vw^2)
    (hA : Ta=80) (hB : Tw+1000*10*side^3=80) :
    Tw=20 ∧ Tw/Ta=1/4 ∧ side^3=3/500 ∧ (181/1000:ℝ)<side ∧ side<183/1000 := by
  have ht : Tw=Ta/4 := by rw [ha,hw,hv]; ring
  have htw : Tw=20 := by linarith
  have hc : side^3=3/500 := by linarith
  have hlo : (181/1000:ℝ)<side := by
    by_contra! h
    have hle := pow_le_pow_left₀ hs.le h 3
    norm_num at hle; linarith
  have hhi : side<183/1000 := by
    by_contra! h
    have hle := pow_le_pow_left₀ (show (0:ℝ)≤183/1000 by norm_num) h 3
    norm_num at hle; linarith
  exact ⟨htw,by rw [htw,hA]; norm_num,hc,hlo,hhi⟩
#print axioms coupled
end PhysicsPilot.Range0151_0200.N0191
