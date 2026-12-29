import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Materials 12 (2019) 2099, Eq. 8, DOI 10.3390/ma12132099.
Normal-incidence absorption in passive acoustic impedance model for
building/environmental noise absorption. Prove energy fraction bounds,
exact perfect absorption iff matched resistance and vanishing reactance,
and exact shortfall formula. No resonator design is modeled. -/
namespace PhysicsPilot.Range0051_0100.N0081
noncomputable def alpha (r x : ℝ) := 4*r/((1+r)^2+x^2)

theorem gap (r x : ℝ) (hr : 0≤r) :
    1-alpha r x=((r-1)^2+x^2)/((1+r)^2+x^2) := by
  have hd : 0<(1+r)^2+x^2 := by positivity
  unfold alpha
  field_simp [ne_of_gt hd]
  ring

theorem bounds (r x : ℝ) (hr : 0≤r) : 0≤alpha r x ∧ alpha r x≤1 := by
  constructor
  · unfold alpha
    positivity
  · have h := gap r x hr
    have hp : 0≤((r-1)^2+x^2)/((1+r)^2+x^2) := by positivity
    linarith

theorem perfect_iff (r x : ℝ) (hr : 0≤r) : alpha r x=1 ↔ r=1 ∧ x=0 := by
  have hd : 0<(1+r)^2+x^2 := by positivity
  constructor
  · intro H
    unfold alpha at H
    have h := (div_eq_iff (ne_of_gt hd)).mp H
    have hz : (r-1)^2+x^2=0 := by nlinarith only [h]
    constructor <;> nlinarith [sq_nonneg (r-1),sq_nonneg x]
  · rintro ⟨rfl,rfl⟩
    norm_num [alpha]

#print axioms gap
#print axioms bounds
#print axioms perfect_iff
end PhysicsPilot.Range0051_0100.N0081
