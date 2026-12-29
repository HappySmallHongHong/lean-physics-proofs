import Mathlib.Tactic
namespace PhysicsPilot.Range0151_0200.N0152
-- AAPT 2018 Q36 p6: ideal vertical linear spring equilibrium stretch0.02m;
-- g10, mass0.30kg, small linear motion. p denotes pi, positive period.
theorem period_squared (m k p T : ℝ) (hm : 0<m) (hk : k*0.02=m*10)
    (ht : k*T^2=4*p^2*m) : T^2=0.008*p^2 := by
  have he : k=500*m := by linarith
  rw [he] at ht
  apply mul_left_cancel₀ (ne_of_gt hm)
  nlinarith
theorem estimate (p T : ℝ) (hp1 : 3.14<p) (hp2 : p<3.15)
    (hT : 0<T) (h : T^2=0.008*p^2) : 0.28<T ∧ T<0.29 := by
  have hlo : (3.14:ℝ)^2<p^2 := by nlinarith [mul_pos (sub_pos.mpr hp1) (show 0<p+3.14 by linarith)]
  have hhi : p^2<(3.15:ℝ)^2 := by nlinarith [mul_pos (sub_pos.mpr hp2) (show 0<p+3.15 by linarith)]
  constructor
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤0.28+T by linarith)]
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤T+0.29 by linarith)]
#print axioms period_squared
#print axioms estimate
end PhysicsPilot.Range0151_0200.N0152
