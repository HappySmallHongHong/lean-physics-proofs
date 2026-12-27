import Mathlib.Tactic
/-! AAPT PhysicsBowl 2026 Q31 p.7, official solution p.2. The answer (fraction
halves) is correct, but the explanation's force-doubling statement omits
the actual change in submerged volume. In equilibrium the buoyant force is
mg in both fluids. B=rho*g*submergedVolume; rho2=2rho. Positivity explicit.
https://aapt.org/Programs/PhysicsBowl/upload/2026-Answers-solutions.pdf#page=2 -/
namespace PhysicsBatch03.PB2026Q31Erratum
theorem equilibrium (rho g m vol v1 v2 B1 B2 : ℝ) (hr : 0<rho) (hg : 0<g)
    (_hm : 0<m) (_hv : 0<vol)
    (hb1 : B1=rho*g*v1) (hb2 : B2=(2*rho)*g*v2)
    (he1 : B1=m*g) (he2 : B2=m*g) :
    B1=B2 ∧ v2=v1/2 ∧ v2/vol=(v1/vol)/2 := by
  have h : rho*g*(v1-2*v2)=0 := by nlinarith
  have hv2 : v2=v1/2 := by
    have hh := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hr.ne' hg.ne')
    linarith
  refine ⟨he1.trans he2.symm,hv2,?_⟩
  rw [hv2]
  ring
#print axioms equilibrium
end PhysicsBatch03.PB2026Q31Erratum
