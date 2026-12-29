import Mathlib.Tactic
/-! AAPT PhysicsBowl 2016 Q7 p3. Identical positive resistivity, length L and radius r;
source second L/2,r/2 and third L/4,r/2. Ideal uniform cylinders, not heating. -/
namespace PhysicsPilot.Range0151_0200.N0185
noncomputable def resistance (rho L r : ℝ) := rho*L/(Real.pi*r^2)
theorem ratios (rho L r : ℝ) (hrho : 0<rho) (hL : 0<L) (hr : 0<r) :
    resistance rho (L/2) (r/2) = 2*resistance rho L r ∧
    resistance rho (L/4) (r/2) = resistance rho L r ∧
    resistance rho L r < resistance rho (L/2) (r/2) := by
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h : 0<resistance rho L r := by unfold resistance; positivity
  have he : resistance rho (L/2) (r/2) = 2*resistance rho L r := by
    unfold resistance; field_simp [ne_of_gt hr,hp]; ring
  refine ⟨he, ?_, ?_⟩
  · unfold resistance; field_simp [ne_of_gt hr,hp]; ring
  · rw [he]; linarith
#print axioms ratios
end PhysicsPilot.Range0151_0200.N0185
