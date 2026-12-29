import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Energies 17 (2024) 3444, Eqs 1 and 4–7, DOI 10.3390/en17143444.
Liu–Jordan unobstructed isotropic sky and ground-reflected components of
tilted solar irradiance, excluding variable direct beam. Derive their
weighted-average bounds and exact comparison/tilt-independence criterion. -/
namespace PhysicsPilot.Range0051_0100.N0078
noncomputable def sky (β : ℝ) := (1+Real.cos β)/2
noncomputable def ground (β : ℝ) := (1-Real.cos β)/2
noncomputable def nondirect (DIF GHI ρ β : ℝ) :=
  DIF*sky β+ρ*GHI*ground β

theorem view_partition (β : ℝ) : 0≤sky β ∧ 0≤ground β ∧ sky β+ground β=1 := by
  unfold sky ground
  exact ⟨by linarith [Real.neg_one_le_cos β],by linarith [Real.cos_le_one β],by ring⟩

theorem bounds (DIF GHI ρ β : ℝ) :
    min DIF (ρ*GHI)≤nondirect DIF GHI ρ β ∧
    nondirect DIF GHI ρ β≤max DIF (ρ*GHI) := by
  obtain ⟨hs,hg,hsum⟩ := view_partition β
  unfold nondirect
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (min_le_left DIF (ρ*GHI))) hs,
       mul_nonneg (sub_nonneg.mpr (min_le_right DIF (ρ*GHI))) hg,
       congrArg (fun x => min DIF (ρ*GHI)*x) hsum]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (le_max_left DIF (ρ*GHI))) hs,
       mul_nonneg (sub_nonneg.mpr (le_max_right DIF (ρ*GHI))) hg,
       congrArg (fun x => max DIF (ρ*GHI)*x) hsum]

theorem tilt_difference (DIF GHI ρ β₁ β₂ : ℝ) :
    nondirect DIF GHI ρ β₁-nondirect DIF GHI ρ β₂ =
      (DIF-ρ*GHI)*(Real.cos β₁-Real.cos β₂)/2 := by
  unfold nondirect sky ground
  ring

theorem constant_iff (DIF GHI ρ : ℝ) :
    (∀ β, nondirect DIF GHI ρ β=DIF) ↔ DIF=ρ*GHI := by
  constructor
  · intro H
    have hp := H Real.pi
    simp [nondirect,sky,ground] at hp
    linarith
  · intro H β
    unfold nondirect sky ground
    rw [← H]
    ring

#print axioms view_partition
#print axioms bounds
#print axioms tilt_difference
#print axioms constant_iff
end PhysicsPilot.Range0051_0100.N0078
