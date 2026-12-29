import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Madrid-Wolff and Forero-Shelton (2019), doi:10.3390/mps2030056,
Eq. (2),(4),(5),(6): model for biological light-sheet microscopy.
All focal lengths are positive magnitudes; no pupil clipping in this model. -/
namespace PhysicsPilot.Range0001_0050.N0031

noncomputable def height (out long short scan cyl obj tube : ℝ) : ℝ :=
  out*(long/short)*(scan/cyl)*(obj/tube)
noncomputable def effectiveNA (na out long short tube scan pupil : ℝ) : ℝ :=
  na*(2*out*(long/short)*(tube/scan))/pupil
noncomputable def waist (lam n : ℝ) : ℝ := lam/(4*n)
noncomputable def rayleigh (lam w : ℝ) : ℝ := Real.pi*w^2/lam

theorem height_waist_invariant (out long short scan cyl obj tube na pupil lam : ℝ)
    (ho : out ≠ 0) (hl : long ≠ 0) (hs : short ≠ 0) (_hscan : scan ≠ 0)
    (hc : cyl ≠ 0) (ht : tube ≠ 0) (hn : na ≠ 0) (_hp : pupil ≠ 0) :
    height out long short scan cyl obj tube *
      waist lam (effectiveNA na out long short tube scan pupil) =
      lam*pupil*scan^2*obj/(8*na*cyl*tube^2) := by
  unfold height waist effectiveNA
  field_simp
  ring

theorem expander_scale (out long short scan cyl obj tube na pupil lam k : ℝ)
    (ho : out ≠ 0) (hl : long ≠ 0) (hs : short ≠ 0) (hscan : scan ≠ 0)
    (_hc : cyl ≠ 0) (ht : tube ≠ 0) (hn : na ≠ 0) (hp : pupil ≠ 0)
    (hk : k ≠ 0) (hlam : lam ≠ 0) :
    height out (k*long) short scan cyl obj tube =
      k*height out long short scan cyl obj tube ∧
    waist lam (effectiveNA na out (k*long) short tube scan pupil) =
      waist lam (effectiveNA na out long short tube scan pupil)/k ∧
    rayleigh lam (waist lam (effectiveNA na out (k*long) short tube scan pupil)) =
      rayleigh lam (waist lam (effectiveNA na out long short tube scan pupil))/k^2 := by
  unfold height waist effectiveNA rayleigh
  constructor
  · ring
  constructor <;> field_simp <;> ring

#print axioms height_waist_invariant
#print axioms expander_scale
end PhysicsPilot.Range0001_0050.N0031
