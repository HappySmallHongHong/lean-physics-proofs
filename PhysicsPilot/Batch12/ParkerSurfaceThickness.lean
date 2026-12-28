import Mathlib.Tactic
/-! Materials 15 (2022) 4755 Eq1. Parker apparent thermal diffusivity
a=1.38 l²/(π² t_half), positive lengths and times. Same fixed diffusivity
implies exact half-time scaling; thickness-only bias is squared. -/
namespace PhysicsBatch12.ParkerSurfaceThickness
noncomputable def diffusivity (l t : ℝ) := 1.38*l^2/(Real.pi^2*t)
theorem paired (l L t T : ℝ) (hl:0<l) (_hL:0<L) (ht:0<t) (hT:0<T)
    (h:diffusivity l t=diffusivity L T) :
    T/t=(L/l)^2 ∧
    diffusivity L t/diffusivity l t=(L/l)^2 := by
  have hpi := Real.pi_pos
  have hp : Real.pi^2≠0 := pow_ne_zero _ (ne_of_gt hpi)
  have h1 : l^2*T=L^2*t := by
    unfold diffusivity at h
    field_simp [hp,ne_of_gt ht,ne_of_gt hT] at h
    have hfac : Real.pi^2*(l^2*T-L^2*t)=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hp)
  refine ⟨?_,?_⟩
  · field_simp [ne_of_gt hl,ne_of_gt ht]; nlinarith
  · unfold diffusivity
    field_simp [hp,ne_of_gt hl,ne_of_gt ht]; ring
#print axioms paired
end PhysicsBatch12.ParkerSurfaceThickness
