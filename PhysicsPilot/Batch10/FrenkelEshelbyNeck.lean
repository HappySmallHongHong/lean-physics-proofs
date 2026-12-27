import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! Materials 12(21)3496, Eqs1–2, early-stage constant viscosity/radius polymer particle neck growth; same parameters in printed models, normalized squared neck ratio 3/2, same neck target gives time factor 3/2. No process design or empirical certification. -/
namespace PhysicsPilot.Batch10.FrenkelEshelbyNeck
theorem comparison (γ η r t u v : ℝ) (hγ : 0<γ) (hη : 0<η) (hr : 0<r)
    (ht : 0<t) (hu : u=Real.sqrt (3*γ*t/(2*η*r)))
    (hv : v=Real.sqrt (γ*t/(η*r))) :
    u^2=3*v^2/2 ∧ v<u := by
  have hu2 : u^2=3*γ*t/(2*η*r) := by rw [hu,Real.sq_sqrt (by positivity)]
  have hv2 : v^2=γ*t/(η*r) := by rw [hv,Real.sq_sqrt (by positivity)]
  have h : u^2=3*v^2/2 := by rw [hu2,hv2]; ring
  have hvp : 0<v := by rw [hv]; exact Real.sqrt_pos.2 (by positivity)
  have hup : 0≤u := by rw [hu]; positivity
  exact ⟨h,by by_contra! hn; nlinarith⟩
theorem same_neck_time (γ η r tF tE z : ℝ) (hγ : 0<γ) (hη : 0<η) (hr : 0<r)
    (hF : z=3*γ*tF/(2*η*r)) (hE : z=γ*tE/(η*r)) :
    tE=3*tF/2 := by
  have h1 := (eq_div_iff (by positivity : (2*η*r : ℝ)≠0)).mp hF
  have h2 := (eq_div_iff (by positivity : (η*r : ℝ)≠0)).mp hE
  have h : γ*(2*tE-3*tF)=0 := by nlinarith
  have := (mul_eq_zero.mp h).resolve_left hγ.ne'
  linarith
#print axioms comparison
#print axioms same_neck_time
end PhysicsPilot.Batch10.FrenkelEshelbyNeck
