import Mathlib.Tactic
namespace PhysicsPilot.Batch09.HollomonAl319
-- https://www.mdpi.com/2075-4701/6/3/43 Eqs6,7,8. Positive true stress and
-- strain; fixed K,n and distinct ordered strain readings within model fit.
theorem identify (K n e1 e2 s1 s2 : ℝ) (hK : 0<K) (he1 : 0<e1) (h12 : e1<e2)
    (h1 : s1=K*e1^n) (h2 : s2=K*e2^n) :
    n=Real.log (s2/s1)/Real.log (e2/e1) ∧ K=s1/e1^n ∧
    Real.log (s1*s2)/2*(Real.log (e2/e1)) =
      Real.log K*(Real.log e2-Real.log e1)+n/2*((Real.log e2)^2-(Real.log e1)^2) := by
  have he2 : 0<e2 := by linarith
  have hs1 : 0<s1 := by rw [h1]; positivity
  have hs2 : 0<s2 := by rw [h2]; positivity
  have hL : 0<Real.log (e2/e1) := Real.log_pos ((lt_div_iff₀ he1).2 (by linarith))
  have hlog1 : Real.log s1=Real.log K+n*Real.log e1 := by rw [h1,Real.log_mul hK.ne' (Real.rpow_pos_of_pos he1 n).ne',Real.log_rpow he1]
  have hlog2 : Real.log s2=Real.log K+n*Real.log e2 := by rw [h2,Real.log_mul hK.ne' (Real.rpow_pos_of_pos he2 n).ne',Real.log_rpow he2]
  refine ⟨(eq_div_iff hL.ne').2 ?_, (eq_div_iff (Real.rpow_pos_of_pos he1 n).ne').2 h1.symm, ?_⟩
  · rw [Real.log_div hs2.ne' hs1.ne',Real.log_div he2.ne' he1.ne',hlog1,hlog2]
    ring
  · rw [Real.log_mul hs1.ne' hs2.ne',Real.log_div he2.ne' he1.ne',hlog1,hlog2]
    ring
#print axioms identify
end PhysicsPilot.Batch09.HollomonAl319
