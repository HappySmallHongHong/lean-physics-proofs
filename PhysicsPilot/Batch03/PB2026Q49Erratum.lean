import Mathlib.Tactic
/-! AAPT PhysicsBowl 2026 Q49 p.10. Official solution p.3 already flags the
switch of P1 and P2 in answer option C. This independently verifies the
correct pressure difference for steady incompressible horizontal ideal flow,
not an experimental Bernoulli law. Areas A1,A2>0, positive speed v1; rho>0.
https://aapt.org/Programs/PhysicsBowl/upload/2026-Answers-solutions.pdf#page=3 -/
namespace PhysicsBatch03.PB2026Q49Erratum
theorem correct (A1 A2 rho v1 v2 P1 P2 : ℝ) (_hA1 : 0<A1) (hA2 : 0<A2)
    (hsmall : A2<A1) (hr : 0<rho) (hv : 0<v1)
    (hc : A1*v1=A2*v2) (hb : P1+rho*v1^2/2=P2+rho*v2^2/2) :
    P1-P2=rho*v1^2*((A1/A2)^2-1)/2 ∧ 0<P1-P2 := by
  have hv2 : v2=A1*v1/A2 := (eq_div_iff hA2.ne').2 (by linarith)
  have he : P1-P2=rho*v1^2*((A1/A2)^2-1)/2 := by
    have h : P1-P2=rho*(v2^2-v1^2)/2 := by linarith
    rw [h,hv2]
    ring
  have hrat : 1<A1/A2 := (lt_div_iff₀ hA2).2 (by linarith)
  have hs : 0<(A1/A2)^2-1 := by nlinarith [mul_pos (sub_pos.mpr hrat) (show 0<A1/A2+1 by linarith)]
  rw [he]
  exact ⟨rfl,by positivity⟩
#print axioms correct
end PhysicsBatch03.PB2026Q49Erratum
