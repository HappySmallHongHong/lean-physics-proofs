import Mathlib.Tactic
/-! AAPT PhysicsBowl 2022 Q22, p.5. Constant tangential acceleration from rest, equal radial and tangential acceleration. Positive radius, acceleration, elapsed time.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=5 -/
namespace PhysicsPilot.Range0051_0100.N0087
theorem elapsed (r a v t : ℝ) (hr:0<r) (ha:0<a) (_ht:0≤t)
    (motion:v=a*t) (radial:v^2/r=a) : t^2=r/a := by
  have he : v^2=a*r := (div_eq_iff hr.ne').1 radial
  apply (eq_div_iff ha.ne').2
  apply mul_left_cancel₀ ha.ne'
  rw [motion] at he
  nlinarith
theorem answer (v t:ℝ) (ht:0≤t) (motion:v=10*t) (radial:v^2/40=10) :
    t=2 := by
  have he := elapsed 40 10 v t (by norm_num) (by norm_num) ht motion radial
  have hs : t^2=(2:ℝ)^2 := by norm_num at he ⊢; exact he
  exact (sq_eq_sq₀ ht (by norm_num)).1 hs
#print axioms elapsed
#print axioms answer
end PhysicsPilot.Range0051_0100.N0087
