import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! AAPT 2024 PhysicsBowl question 37, exam p.8, official answer p.4.
The answer choice and worked conclusion omit one sine factor under the radical.
Here s=sin θ with 0<s<1; ideal horizontal circular motion with radial force T*s.
This is a conditional model of the printed equations, not a proof of physical laws.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=8
https://www.aapt.org/Programs/PhysicsBowl/upload/2024-Answers-solutions_v2.pdf#page=4
-/
namespace PhysicsBatch04.PB2024Q37Erratum
theorem corrected_speed (m L T s r v : ℝ)
    (hm : 0<m) (hL : 0<L) (hT : 0<T) (hs : 0<s) (hs1 : s<1)
    (hv : 0≤v) (hr : r=L*s) (hforce : m*v^2=T*s*r) :
    v^2=T*L*s^2/m ∧ v=s*Real.sqrt (T*L/m) ∧
    v < Real.sqrt (T*L*s/m) := by
  have hTL : 0<T*L := mul_pos hT hL
  have hK : 0<T*L/m := div_pos hTL hm
  have hV : v^2=T*L*s^2/m := by
    apply (eq_div_iff hm.ne').2
    rw [hr] at hforce
    linear_combination hforce
  have hS : (s*Real.sqrt (T*L/m))^2 = T*L*s^2/m := by
    rw [mul_pow, Real.sq_sqrt hK.le]
    ring
  have hEq : v=s*Real.sqrt (T*L/m) := by
    apply (sq_eq_sq₀ hv (mul_nonneg hs.le (Real.sqrt_nonneg _))).mp
    exact hV.trans hS.symm
  have hPos : 0<T*L*s/m := div_pos (mul_pos hTL hs) hm
  have hd : s^2<s := by nlinarith [mul_pos hs (sub_pos.mpr hs1)]
  have hlt : T*L*s^2/m < T*L*s/m := by
    apply (div_lt_div_iff_of_pos_right hm).2
    exact mul_lt_mul_of_pos_left hd hTL
  refine ⟨hV,hEq,?_⟩
  have hx : (Real.sqrt (T*L*s/m))^2 = T*L*s/m := Real.sq_sqrt hPos.le
  by_contra hn
  have hz := pow_le_pow_left₀ (Real.sqrt_nonneg (T*L*s/m)) (le_of_not_gt hn) 2
  linarith
#print axioms corrected_speed
end PhysicsBatch04.PB2024Q37Erratum
