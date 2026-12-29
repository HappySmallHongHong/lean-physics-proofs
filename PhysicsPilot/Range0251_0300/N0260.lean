import Mathlib.Tactic
/- Source: https://www.mdpi.com/2077-0375/13/5/492
Membranes 13(5)492 Eq11, rational fluorescence recovery F(t)=F∞−A/(B+2t/τ), A=Fi*K*Mf>0,B=1+γ²>0. Mathematical optical recovery only. -/
namespace PhysicsPilot.Range0251_0300.N0260
noncomputable def trace (P A B tau t : ℝ) := P-A/(B+2*t/tau)
theorem strict_recovery (P A B tau s t : ℝ) (hA:0<A) (hB:0<B) (htau:0<tau)
    (hs:0≤s) (hst:s<t) :
    trace P A B tau s<trace P A B tau t := by
  have hds : 0<B+2*s/tau := add_pos_of_pos_of_nonneg hB (by positivity)
  have hdt : B+2*s/tau < B+2*t/tau := by
    exact add_lt_add_left (div_lt_div_of_pos_right (by linarith) htau) _
  have hh := div_lt_div_of_pos_left hA hds hdt
  unfold trace; linarith
theorem half_recovery (P A B tau t : ℝ) (hA:0<A) (hB:0<B) (htau:0<tau) (ht:0≤t) :
    trace P A B tau t=(trace P A B tau 0+P)/2 ↔ t=tau*B/2 := by
  have hb : B≠0 := hB.ne'
  have hd : B+2*t/tau≠0 := (add_pos_of_pos_of_nonneg hB (by positivity : 0≤2*t/tau)).ne'
  unfold trace
  simp only [mul_zero,zero_div,add_zero]
  constructor
  · intro h
    field_simp [hb,htau.ne',hd] at h
    have e : A*(B*tau-2*t)=0 := by linear_combination -h
    have z := (mul_eq_zero.mp e).resolve_left hA.ne'
    linarith
  · intro h; rw [h]; field_simp [hb,htau.ne']; ring
#print axioms strict_recovery
#print axioms half_recovery
end PhysicsPilot.Range0251_0300.N0260
