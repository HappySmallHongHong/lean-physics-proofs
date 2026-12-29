import Mathlib.Tactic
/-! AAPT 2025 PhysicsBowl Q33, p.8.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=8
Insulated sealed vessel, one half containing ideal monatomic gas and
other half vacuum. Free expansion: total work on surroundings and heat
inflow both zero; piston negligible mass and final equilibrium, no energy
stored in piston. Ignore gravitational gas energy as in textbook model.
SI n mol, R J/(mol K), temperature K, pressure Pa, volume m³, energies J.
Ideal gas internal energy U=3nRT/2. Derive Tf=T1 and pressure half. -/
namespace PhysicsPilot.Range0001_0050.N0010

theorem free_expansion (n R T1 Tf V P1 Pf U1 Uf Q W : ℝ)
    (hn : 0<n) (hR : 0<R) (hV : 0<V)
    (hu1 : U1=3*n*R*T1/2) (huf : Uf=3*n*R*Tf/2)
    (hfirst : Uf-U1=Q-W) (had : Q=0) (hfree : W=0)
    (hgas1 : P1*V=n*R*T1) (hgasf : Pf*(2*V)=n*R*Tf) :
    Tf=T1 ∧ Pf=P1/2 := by
  rw [had,hfree,sub_zero] at hfirst
  have hprod : n*R*(Tf-T1)=0 := by nlinarith only [hu1,huf,hfirst]
  have hneq : n*R≠0 := mul_ne_zero (ne_of_gt hn) (ne_of_gt hR)
  have hzero : Tf-T1=0 := (mul_eq_zero.mp hprod).resolve_left hneq
  have ht : Tf=T1 := sub_eq_zero.mp hzero
  rw [ht] at hgasf
  have he : (2*Pf-P1)*V=0 := by nlinarith only [hgas1,hgasf]
  have hz := (mul_eq_zero.mp he).resolve_right (ne_of_gt hV)
  exact ⟨ht,by linarith⟩

theorem concrete : ∃ (Tf Pf U1 Uf : ℝ),
    U1=3*1*8*300/2 ∧ Uf=3*1*8*Tf/2 ∧ Uf-U1=0-0 ∧
    (2400:ℝ)*1=1*8*300 ∧ Pf*(2*1)=1*8*Tf := by
  exact ⟨300,1200,3600,3600,by norm_num⟩

#print axioms free_expansion
#print axioms concrete
end PhysicsPilot.Range0001_0050.N0010
