import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Energies 2017 10(8), 1183, doi:10.3390/en10081183,
inverted triangular fin thermal resistance, Eq. (2)–(4).
Conditional comparison holding h and fin efficiency fixed; this is
not an assertion about the experimentally optimal fin number. -/
namespace PhysicsPilot.Range0001_0050.N0029

noncomputable def finArea (t l height : ℝ) : ℝ :=
  (t+l)*height+Real.sqrt (l^2+height^2)*t
noncomputable def effArea (t l d height eta n : ℝ) : ℝ :=
  Real.pi*l*d-t*l*n+eta*n*finArea t l height
noncomputable def res (t l d height eta h n : ℝ) : ℝ :=
  1/(h*effArea t l d height eta n)

theorem added_fin_iff (t l d height eta h n₁ n₂ : ℝ)
    (hh : 0<h) (hn : n₁<n₂)
    (hp1 : 0<effArea t l d height eta n₁)
    (hp2 : 0<effArea t l d height eta n₂) :
    res t l d height eta h n₂ < res t l d height eta h n₁ ↔
      t*l < eta*finArea t l height := by
  have hp1' : 0<h*effArea t l d height eta n₁ := mul_pos hh hp1
  have hp2' : 0<h*effArea t l d height eta n₂ := mul_pos hh hp2
  unfold res
  rw [div_lt_div_iff₀ hp2' hp1']
  simp only [one_mul]
  rw [mul_lt_mul_left hh]
  have heq : effArea t l d height eta n₂-effArea t l d height eta n₁ =
      (n₂-n₁)*(eta*finArea t l height-t*l) := by
    unfold effArea
    ring
  have hp : 0<n₂-n₁ := sub_pos.mpr hn
  constructor
  · intro hlt
    have hpos : 0<(n₂-n₁)*(eta*finArea t l height-t*l) := by rw [← heq]; linarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hp).mp hpos)
  · intro hlt
    have hpos := mul_pos hp (sub_pos.mpr hlt)
    rw [← heq] at hpos
    linarith

#print axioms added_fin_iff
end PhysicsPilot.Range0001_0050.N0029
