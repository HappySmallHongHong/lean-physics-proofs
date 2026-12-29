import Mathlib.Tactic
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2012.pdf#page=9
AAPT 2012 Q39 p9. Ideal classroom lamp circuit with internal source resistance r and two identical lamps B. Equal brightness for bulb1 and positive currents implies closed total current twice open. KVL divides out B. -/
namespace PhysicsPilot.Range0251_0300.N0267
theorem unchanged_brightness (E r R S B u v : ℝ) (hB:0<B) (hi:0<u) (hj:0<v)
    (hopen:E=u*(r+R+B)) (hclosed:E=v*(2*(r+S)+B))
    (hpow:u^2*B=v^2*B) : S=(R-r)/2 := by
  have hs : (u-v)*(u+v)*B=0 := by nlinarith
  have hdiff : u-v=0 := by
    have z := (mul_eq_zero.mp hs).resolve_right hB.ne'
    exact (mul_eq_zero.mp z).resolve_right (add_pos hi hj).ne'
  have hj' : v=u := by linarith
  rw [hj'] at hclosed
  have h : u*(r+R+B-(2*(r+S)+B))=0 := by nlinarith
  have h1 := (mul_eq_zero.mp h).resolve_left hi.ne'
  linarith
theorem exam (S : ℝ) (h:S=(26-8)/2) : S=9 := by norm_num at h ⊢; exact h
#print axioms unchanged_brightness
#print axioms exam
end PhysicsPilot.Range0251_0300.N0267
