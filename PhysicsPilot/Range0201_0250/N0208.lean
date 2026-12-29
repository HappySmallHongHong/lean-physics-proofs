import Mathlib.Tactic
/-! AAPT 2015 Q32 p8. Total distance 200 m, 72 m over stage one.
A non-reversing deceleration over stage two is bounded by 48 m.
Reversing stage: T=turning time, aT=6; triangular areas sum128. -/
namespace PhysicsPilot.Range0201_0250.N0208
theorem no_reversal_impossible (d : ℝ) (h : d≤48) : 72+d<200 := by linarith
theorem turn_time (T a : ℝ) (ht : 0<T) (h8 : T<8) (ha : a*T=6)
    (hd : 3*T+a*(8-T)^2/2=128) :
    3*T^2-88*T+96=0 ∧ 1.13<T ∧ T<1.14 ∧ 5.2<a ∧ a<5.4 := by
  have hpoly : 3*T^2-88*T+96=0 := by
    have hh := congrArg (fun x : ℝ => 2*T*x) hd
    have hr := congrArg (fun x : ℝ => x*(8-T)^2) ha
    nlinarith [hh,hr]
  have hl : 1.13<T := by
    by_contra! hn
    have q := mul_nonneg (sub_nonneg.mpr hn) (show 0≤88-3*(T+1.13) by linarith)
    nlinarith
  have hu : T<1.14 := by
    by_contra! hn
    have q := mul_nonneg (sub_nonneg.mpr hn) (show 0≤88-3*(T+1.14) by linarith)
    nlinarith
  have hal : 5.2<a := by
    by_contra! h
    have q := mul_nonneg (sub_nonneg.mpr h) (le_of_lt ht)
    nlinarith
  have hau : a<5.4 := by
    by_contra! h
    have q := mul_nonneg (sub_nonneg.mpr h) (le_of_lt ht)
    nlinarith
  exact ⟨hpoly,hl,hu,hal,hau⟩
theorem unique_turn (T U : ℝ) (_ht : 0<T) (ht8 : T<8) (_hu : 0<U) (hu8 : U<8)
    (hT : 3*T^2-88*T+96=0) (hU : 3*U^2-88*U+96=0) : T=U := by
  have h : (T-U)*(3*(T+U)-88)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith))
#print axioms no_reversal_impossible
#print axioms turn_time
#print axioms unique_turn
end PhysicsPilot.Range0201_0250.N0208
