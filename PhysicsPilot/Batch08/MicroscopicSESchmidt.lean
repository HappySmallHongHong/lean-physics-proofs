import Mathlib.Tactic
namespace PhysicsPilot.Batch08.MicroscopicSESchmidt
-- https://www.mdpi.com/1420-3049/29/23/5587 Eqs3,7,8 simulated-fluid model.
-- delta cubed times density = 1; all factors nonzero.
theorem combine (D eta delta kb T alpha rho m Sc : ℝ)
    (hD : D≠0) (hkb : kb≠0) (hT : T≠0) (hr : rho≠0)
    (hm : m≠0) (ha : alpha≠0) (hd : delta^3*rho=1)
    (hs : D*eta*delta/(kb*T)=alpha) (hc : Sc=eta/(m*rho*D)) :
    Sc=eta^2*delta^4/(alpha*m*kb*T) := by
  have hs' : D*eta*delta=alpha*(kb*T) :=
    (div_eq_iff (mul_ne_zero hkb hT)).mp hs
  rw [hc]
  field_simp
  calc
    eta * (alpha*m*kb*T) = m*eta*(D*eta*delta) := by nlinarith [congrArg (fun x : ℝ => m*eta*x) hs']
    _ = eta^2*delta^4*(m*rho*D) := by
      calc
        m*eta*(D*eta*delta) = m*eta*(D*eta*delta)*(delta^3*rho) := by rw [hd]; ring
        _ = _ := by ring
#print axioms combine
end PhysicsPilot.Batch08.MicroscopicSESchmidt
