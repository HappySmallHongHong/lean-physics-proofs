import Mathlib.Tactic
namespace PhysicsPilot.Batch08.PhotoCompensationNonrect
-- https://www.mdpi.com/1999-4907/9/3/109 Eqs1,2. Gross denotes the smaller root. P = P_n,max + R, R = dark respiration.
-- Thus P-R is the paper net maximum, and P-theta*R is net max + R*(1-theta).
theorem compensation (alpha I P theta R : ℝ) (ha : 0<alpha)
    (hP : R<P) (ht : theta≠0)
    (hdisc : 0≤(alpha*I+P)^2-4*I*alpha*theta*P)
    (h : (alpha*I+P-Real.sqrt ((alpha*I+P)^2-4*I*alpha*theta*P))/(2*theta)=R) :
    I=R*(P-theta*R)/(alpha*(P-R)) := by
  have he := (div_eq_iff (mul_ne_zero (by norm_num) ht)).mp h
  have hs : Real.sqrt ((alpha*I+P)^2-4*I*alpha*theta*P)=alpha*I+P-R*(2*theta) := by linarith
  have hs2 := Real.sq_sqrt hdisc
  rw [hs] at hs2
  have hp : theta*(alpha*I*(P-R)-R*(P-theta*R))=0 := by nlinarith
  have hn := (mul_eq_zero.mp hp).resolve_left ht
  exact (eq_div_iff (mul_ne_zero (ne_of_gt ha) (ne_of_gt (sub_pos.mpr hP)))).2 (by nlinarith)
#print axioms compensation
end PhysicsPilot.Batch08.PhotoCompensationNonrect
