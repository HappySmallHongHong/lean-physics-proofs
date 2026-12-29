import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Membranes 13 (2023) 535, Eqs 1–6, DOI 10.3390/membranes13050535.
Constant-flux cake/gel filtration of water; derive the fouling index from
two pressure samples and the exact normalized index in Eq. 6. Fixed
porosity, density, diameter and viscosity within the cake-phase model. -/
namespace PhysicsPilot.Range0051_0100.N0079
noncomputable def cake (ε ρ d : ℝ) := 180*(1-ε)/(ρ*d^2*ε^3)
def pressure (J η R I t : ℝ) := J*η*R+J^2*η*I*t
noncomputable def index (η₀ I P₀ A₀ : ℝ) := η₀*I/(2*P₀*A₀^2)

theorem slope_recover (J η R I t₁ t₂ : ℝ) (hJ : 0<J) (hη : 0<η)
    (ht : t₁<t₂) :
    ((pressure J η R I t₂-pressure J η R I t₁)/(t₂-t₁))/(J^2*η)=I := by
  unfold pressure
  field_simp [ne_of_gt hJ,ne_of_gt hη,ne_of_gt (sub_pos.mpr ht)]
  ring

theorem normalized_formula (ε ρ d C η₀ P₀ A₀ : ℝ)
    (hε : 0<ε) (hρ : 0<ρ) (hd : 0<d) (hP : 0<P₀) (hA : 0<A₀) :
    index η₀ (cake ε ρ d*C) P₀ A₀ =
      90*η₀*(1-ε)*C/(P₀*A₀^2*ρ*d^2*ε^3) := by
  unfold index cake
  field_simp [ne_of_gt hε,ne_of_gt hρ,ne_of_gt hd,ne_of_gt hP,ne_of_gt hA]
  ring

theorem concentration_identifiable (ε ρ d C₁ C₂ η₀ P₀ A₀ : ℝ)
    (hε : 0<ε) (hε' : ε<1) (hρ : 0<ρ) (hd : 0<d)
    (hη : 0<η₀) (hP : 0<P₀) (hA : 0<A₀) :
    index η₀ (cake ε ρ d*C₁) P₀ A₀ =
      index η₀ (cake ε ρ d*C₂) P₀ A₀ ↔ C₁=C₂ := by
  have hc : 0<cake ε ρ d := by
    unfold cake
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hε')) (by positivity)
  unfold index
  constructor
  · intro H
    have hD : 0<2*P₀*A₀^2 := by positivity
    exact mul_left_cancel₀ (ne_of_gt hc)
      (mul_left_cancel₀ (ne_of_gt hη) ((div_left_inj' (ne_of_gt hD)).mp H))
  · rintro rfl
    rfl

#print axioms slope_recover
#print axioms normalized_formula
#print axioms concentration_identifiable
end PhysicsPilot.Range0051_0100.N0079
