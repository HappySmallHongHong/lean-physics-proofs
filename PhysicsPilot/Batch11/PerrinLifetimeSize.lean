import Mathlib.Tactic
/-! Pharmaceutics14(11)2498 Eq2,3. Single rotational correlation time for
sphere, no other depolarization; fixed positive viscosity η, absolute T,
molar-volume convention consistent with R. Only modeled anisotropy inversion. -/
namespace PhysicsBatch11.PerrinLifetimeSize
theorem invert (r0 tau theta eta V R T r : ℝ) (hr0 : 0<r0) (ht : 0<tau)
    (hth : 0<theta) (heta : 0<eta) (hR : 0<R) (hT : 0<T)
    (h1 : theta=eta*V/(R*T)) (h2 : r=r0/(1+tau/theta)) :
    0<r ∧ r<r0 ∧ theta=tau*r/(r0-r) ∧ V=R*T*tau*r/(eta*(r0-r)) := by
  have hd : 0<1+tau/theta := by positivity
  have hp : 0<r := by rw [h2];positivity
  have hlt : r<r0 := by rw [h2];apply (div_lt_iff₀ hd).2; nlinarith [mul_pos hr0 (div_pos ht hth)]
  have hcross := (eq_div_iff hd.ne').1 h2
  have hcross2 : r*(theta+tau)=r0*theta := by
    field_simp [hth.ne'] at hcross
    nlinarith
  have hv := (eq_div_iff (mul_pos hR hT).ne').1 h1
  have hdiff : 0<r0-r := by linarith
  have htheta : theta=tau*r/(r0-r) := (eq_div_iff hdiff.ne').2 (by nlinarith)
  refine ⟨hp,hlt,htheta,?_⟩
  apply (eq_div_iff (mul_pos heta hdiff).ne').2
  have hthcross : theta*(r0-r)=tau*r := by nlinarith
  linear_combination -(r0-r)*hv + (R*T)*hthcross
#print axioms invert
end PhysicsBatch11.PerrinLifetimeSize
