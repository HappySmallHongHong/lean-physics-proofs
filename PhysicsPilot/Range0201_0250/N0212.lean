import Mathlib.Tactic
/-! AAPT 2015 Q40 p9. m=2kg,L=2.5m,v=4m/s,g=10;
steady conical equilibrium T c=20,T s²=12.8,s²+c²=1. -/
namespace PhysicsPilot.Range0201_0250.N0212
theorem tension (T s c : ℝ) (ht:0<T) (hcs:s^2+c^2=1)
    (hv:T*c=20) (hh:T*s^2=12.8) :
    T^2-12.8*T-400=0 ∧ 27.3<T ∧ T<27.5 := by
  have h1 := congrArg (fun z : ℝ => z^2) hv
  have h2 := congrArg (fun z : ℝ => T*z) hh
  have h3 := congrArg (fun z : ℝ => T^2*z) hcs
  have hp : T^2-12.8*T-400=0 := by nlinarith [h1,h2,h3]
  refine ⟨hp,?_,?_⟩
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤T+27.3-12.8 by linarith)]
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤T+27.5-12.8 by linarith)]
theorem unique_positive (T U : ℝ) (ht:0<T) (hu:0<U)
    (hT:T^2-12.8*T-400=0) (hU:U^2-12.8*U-400=0) : T=U := by
  have hs : (T+U)^2 = 12.8*(T+U)+800+2*T*U := by nlinarith
  have hp : 12.8<T+U := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤T+U by linarith),mul_pos ht hu]
  have h : (T-U)*(T+U-12.8)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith))
#print axioms tension
#print axioms unique_positive
end PhysicsPilot.Range0201_0250.N0212
