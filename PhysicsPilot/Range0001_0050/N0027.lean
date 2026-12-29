import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
/-! "Blind assessment of localisation microscope image resolution", Rees et al., Optical Nanoscopy
(2012) 1:12, doi:10.1186/2192-2853-1-12, Gaussian LEF/PSF Sparrow threshold.
Author manuscript: https://api.repository.cam.ac.uk/server/api/core/bitstreams/29784f81-f543-4eee-b73e-54449daaf436/content#page=4
Equal-amplitude equal-width Gaussian signals, midpoint second derivative criterion.
Only the ideal mathematical local curvature threshold is proved, not specimen resolution. -/
namespace PhysicsPilot.Range0001_0050.N0027
noncomputable section
def g (a c x:ℝ) : ℝ := Real.exp (-a*(x-c)^2)
def pair (a d x:ℝ) : ℝ := g a d x+g a (-d) x
theorem g_hasDeriv (a c x:ℝ) :
    HasDerivAt (g a c) ((-2*a*(x-c))*g a c x) x := by
  have h := (((hasDerivAt_id x).sub_const c).pow 2).const_mul (-a)
  have he := h.exp
  convert he using 1
  simp [g]; ring
theorem g_deriv (a c:ℝ) :
    deriv (g a c) = fun x=> (-2*a*(x-c))*g a c x := by
  funext x
  exact (g_hasDeriv a c x).deriv
theorem g_second (a c x:ℝ) :
    HasDerivAt (deriv (g a c)) ((4*a^2*(x-c)^2-2*a)*g a c x) x := by
  rw [g_deriv]
  have h := (((hasDerivAt_id x).sub_const c).const_mul (-2*a)).mul (g_hasDeriv a c x)
  convert h using 1
  simp only [id_eq]; ring
theorem pair_deriv (a d:ℝ) : deriv (pair a d) =
    fun x=> deriv (g a d) x+deriv (g a (-d)) x := by
  funext x
  exact ((g_hasDeriv a d x).add (g_hasDeriv a (-d) x)).deriv.trans
    (by rw [g_deriv,g_deriv])
theorem stationary (a d:ℝ) : deriv (pair a d) 0=0 := by
  rw [pair_deriv,g_deriv,g_deriv]
  simp [g]
theorem midpoint_curvature (a d:ℝ) :
    deriv (deriv (pair a d)) 0=4*a*(2*a*d^2-1)*Real.exp (-a*d^2) := by
  rw [pair_deriv]
  rw [((g_second a d 0).add (g_second a (-d) 0)).deriv]
  simp [g]
  ring
theorem sparrow (σ d:ℝ) (hσ:0<σ) (hd:0≤d) :
    (deriv (deriv (pair (1/(2*σ^2)) d)) 0>0 ↔ 2*σ<2*d) ∧
    (deriv (deriv (pair (1/(2*σ^2)) d)) 0=0 ↔ 2*σ=2*d) := by
  rw [midpoint_curvature]
  have hne:σ^2≠0 := by positivity
  have hform : 4*(1/(2*σ^2))*(2*(1/(2*σ^2))*d^2-1)*Real.exp (-(1/(2*σ^2))*d^2)=
      (4*(1/(2*σ^2))*Real.exp (-(1/(2*σ^2))*d^2)/σ^2)*(d^2-σ^2) := by
    field_simp
    ring
  rw [hform]
  have hcoef:0<4*(1/(2*σ^2))*Real.exp (-(1/(2*σ^2))*d^2)/σ^2 := by positivity
  constructor
  · change 0 < _ ↔ _
    rw [mul_pos_iff_of_pos_left hcoef,sub_pos,sq_lt_sq₀ hσ.le hd]
    constructor <;> intro h <;> linarith
  · rw [mul_eq_zero,or_iff_right (ne_of_gt hcoef),sub_eq_zero,sq_eq_sq₀ hd hσ.le]
    constructor <;> intro h <;> linarith
end
#print axioms stationary
#print axioms midpoint_curvature
#print axioms sparrow
#print axioms g_hasDeriv
#print axioms g_deriv
#print axioms g_second
#print axioms pair_deriv

end PhysicsPilot.Range0001_0050.N0027
