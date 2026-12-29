import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0146
-- AAPT 2018 Q14 p3: identical sliding blocks, same constant applied force.
-- F > μ_s mg required for static block to start; once moving, kinetic losses equal.
theorem race (a b d t1 t2 t3 : ℝ)
    (ha : b<a) (hb : 0<b) (_hd : 0<d)
    (h1 : 0<t1) (h2 : 0<t2) (h3 : 0<t3)
    (e1 : a*t1^2=2*d) (e2 : b*t2^2=2*d) (e3 : b*t3^2=2*d) :
    t1<t2 ∧ t2=t3 := by
  have hs : t2^2=t3^2 := by
    apply mul_left_cancel₀ (ne_of_gt hb)
    linarith
  have hprod : (t2-t3)*(t2+t3)=0 := by nlinarith
  have ht : t2=t3 := by
    rcases mul_eq_zero.mp hprod with h | h <;> linarith
  have hp : 0<(a-b)*t1^2 := mul_pos (sub_pos.mpr ha) (by positivity)
  have hsq : 0<b*(t2^2-t1^2) := by nlinarith
  have hdiff : 0<t2^2-t1^2 := pos_of_mul_pos_right hsq hb.le
  have hlt : t1<t2 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤t1+t2 by linarith)]
  exact ⟨hlt,ht⟩
#print axioms race
end PhysicsPilot.Range0101_0150.N0146
