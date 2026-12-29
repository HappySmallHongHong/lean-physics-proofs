import Mathlib.Tactic
namespace PhysicsPilot.Range0151_0200.N0153
-- AAPT 2018 Q41 p7: two equal rest-mass point particles, ideal isolated inelastic
-- collision; initial β=.8. Units c=1, energies and momenta normalized by m.
-- γ positive, total energy E, momentum p and final velocity β=p/E.
theorem collision (gamma E p beta mu : ℝ) (hg : 0<gamma)
    (hgamma : gamma^2*(1-0.8^2)=1)
    (he : E=gamma+1) (hp : p=gamma*0.8)
    (hv : E*beta=p) (hm : mu^2=E^2-p^2) :
    beta=1/2 ∧ mu^2=16/3 := by
  have hprod : (gamma-5/3)*(gamma+5/3)=0 := by nlinarith
  have h : gamma=5/3 := by
    rcases mul_eq_zero.mp hprod with h | h <;> linarith
  have hE : E=8/3 := by linarith
  have hP : p=4/3 := by linarith
  rw [hE,hP] at hv hm
  exact ⟨by linarith,by nlinarith⟩
#print axioms collision
end PhysicsPilot.Range0151_0200.N0153
