import Mathlib.Tactic
/-! AAPT 2023 PhysicsBowl Q31 p.6, ideal amusement-park roller coaster dip.
The normal force at the bottom is 1.5 times mg and radial acceleration v²/r,
r=30m, g=10m/s². Positive passenger mass, nonnegative speed. Textbook
kinematic/force model only, not design or real ride safety guidance.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=6 -/
namespace PhysicsPilot.Range0051_0100.N0072
theorem speed_sq (m g r k N v:ℝ) (hm:0<m) (hr:0<r)
    (hn:N=k*m*g) (force:N-m*g=m*v^2/r) :
    v^2=(k-1)*g*r := by
  have he:= (eq_div_iff hr.ne').mp force
  rw [hn] at he
  apply (mul_left_cancel₀ hm.ne')
  nlinarith
theorem answer (m N v:ℝ) (hm:0<m) (hv:0≤v)
    (hn:N=1.5*m*10) (force:N-m*10=m*v^2/30) :
    v^2=150 ∧ 12.2<v ∧ v<12.3 := by
  have he:=speed_sq m 10 30 1.5 N v hm (by norm_num) hn force
  have hv2:v^2=150 := by linarith
  refine ⟨hv2,?_,?_⟩
  · by_contra! h
    have hh:=pow_le_pow_left₀ hv h 2
    nlinarith
  · by_contra! h
    have hh:=pow_le_pow_left₀ (show (0:ℝ)≤12.3 by norm_num) h 2
    nlinarith
#print axioms speed_sq
#print axioms answer
end PhysicsPilot.Range0051_0100.N0072
