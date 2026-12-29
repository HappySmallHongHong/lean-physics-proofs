import Mathlib.Tactic
/-! AAPT PhysicsBowl 2024 Q17, p.5. Civilian log sliding on a horizontal surface.
Ideal horizontal/vertical force balance at static friction limit, W=500 N,
sin30°=1/2, cos30°=sqrt(3)/2, mu=0.5. No cable engineering claims.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=5 -/
namespace PhysicsPilot.Range0001_0050.N0046
theorem threshold (T N:ℝ)
    (hn:N=500-T/2) (hf:T*Real.sqrt 3/2=N/2) :
    T=1000/(2*Real.sqrt 3+1) ∧ 223<T ∧ T<225 := by
  have hs:0<Real.sqrt 3 := by positivity
  have he : T*(2*Real.sqrt 3+1)=1000 := by nlinarith
  have hT:T=1000/(2*Real.sqrt 3+1) := (eq_div_iff (by positivity)).2 he
  have hsq:(Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hl:1.732<Real.sqrt 3 := by
    by_contra! hh
    have hsq' : (Real.sqrt 3)^2≤(1.732:ℝ)^2 := pow_le_pow_left₀ hs.le hh 2
    linarith
  have hu:Real.sqrt 3<1.733 := by
    by_contra! hh
    have hsq' : (1.733:ℝ)^2≤(Real.sqrt 3)^2 := pow_le_pow_left₀ (by norm_num) hh 2
    linarith
  refine ⟨hT,?_,?_⟩
  · rw [hT]; exact (lt_div_iff₀ (by positivity)).2 (by linarith)
  · rw [hT]; exact (div_lt_iff₀ (by positivity)).2 (by linarith)
theorem threshold_is_min (T T0:ℝ)
    (he:T0*(2*Real.sqrt 3+1)=1000)
    (hmove: (500-T/2)/2≤T*Real.sqrt 3/2) : T0≤T := by
  have hp:0<2*Real.sqrt 3+1 := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [he]
  nlinarith
#print axioms threshold
#print axioms threshold_is_min
end PhysicsPilot.Range0001_0050.N0046
