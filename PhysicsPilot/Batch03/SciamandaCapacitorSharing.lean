import Mathlib.Tactic
/-! R. J. Sciamanda, American Journal of Physics 64 (1996) 1291,
doi:10.1119/1.18373, capacitor charge-sharing example and Fig. 1.
https://sciamanda.com/Mandated.pdf#page=2
Ideal positive capacitances, isolated total charge, equilibrium common voltage,
and electrostatic energy C V²/2 are model assumptions, not empirical laws proved here. -/
namespace PhysicsBatch03.SciamandaCapacitorSharing
noncomputable def energy (C V : ℝ) : ℝ := C*V^2/2
theorem common_voltage (C₁ C₂ V₁ V₂ W : ℝ) (h₁:0<C₁) (h₂:0<C₂)
    (hcharge : C₁*V₁+C₂*V₂=(C₁+C₂)*W) :
    W=(C₁*V₁+C₂*V₂)/(C₁+C₂) := by
  apply (eq_div_iff (by positivity : C₁+C₂≠0)).2
  nlinarith [hcharge]
theorem loss (C₁ C₂ V₁ V₂ W : ℝ) (h₁:0<C₁) (h₂:0<C₂)
    (hcharge : C₁*V₁+C₂*V₂=(C₁+C₂)*W) :
    energy C₁ V₁+energy C₂ V₂-energy (C₁+C₂) W =
    C₁*C₂*(V₁-V₂)^2/(2*(C₁+C₂)) := by
  rw [common_voltage C₁ C₂ V₁ V₂ W h₁ h₂ hcharge]
  unfold energy
  field_simp
  ring
theorem dissipative (C₁ C₂ V₁ V₂ W : ℝ) (h₁:0<C₁) (h₂:0<C₂)
    (hcharge : C₁*V₁+C₂*V₂=(C₁+C₂)*W) :
    0≤energy C₁ V₁+energy C₂ V₂-energy (C₁+C₂) W := by
  rw [loss C₁ C₂ V₁ V₂ W h₁ h₂ hcharge]
  positivity
theorem initially_uncharged_fraction (C₁ C₂ V W : ℝ) (h₁:0<C₁) (h₂:0<C₂)
    (hV:V≠0) (hc:C₁*V=(C₁+C₂)*W) :
    (energy C₁ V-energy (C₁+C₂) W)/energy C₁ V=C₂/(C₁+C₂) := by
  have hl := loss C₁ C₂ V 0 W h₁ h₂ (by simpa using hc)
  simp [energy] at hl
  unfold energy
  rw [show C₁*V^2/2-(C₁+C₂)*W^2/2=C₁*C₂*V^2/(2*(C₁+C₂)) by simpa using hl]
  field_simp
  ring
#print axioms common_voltage
#print axioms loss
#print axioms dissipative
#print axioms initially_uncharged_fraction
end PhysicsBatch03.SciamandaCapacitorSharing
