import Mathlib.Tactic
/-! AAPT 2025 PhysicsBowl Q11, p.4.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=4
SI quantities: mass kg, radius and vertical drop m, v m/s, angular speed rad/s,
moment of inertia kg m², g m/s². Solid disk rolls without sliding or dissipative
work from rest (I=mr²/2, v=rω); gravitational energy lost equals total kinetic
energy gained. For the stated 5 m 30-degree ramp use height 2.5 m and g=10.
The listed 5.7 m/s is the closest option, not rounding the exact value to tenths. -/
namespace PhysicsPilot.Range0001_0050.N0006

theorem squared_speed (m r g h v w I : ℝ)
    (hm : 0<m) (_hr : 0<r)
    (hI : I=m*r^2/2) (hroll : v=r*w)
    (he : m*g*h=m*v^2/2+I*w^2/2) :
    v^2=4*g*h/3 := by
  rw [hI] at he
  have H : m*g*h=3*m*v^2/4 := by rw [hroll] at he ⊢; nlinarith only [he]
  have F : m*(v^2-4*g*h/3)=0 := by nlinarith only [H]
  rcases mul_eq_zero.mp F with H|H
  · linarith
  · linarith

theorem answer (v w I : ℝ) (hv : 0≤v)
    (hI : I=5*(2/5)^2/2) (hroll : v=(2/5)*w)
    (he : 5*10*(5/2:ℝ)=5*v^2/2+I*w^2/2) :
    v=Real.sqrt (100/3) ∧ (57/10:ℝ)<v ∧ v<(58/10:ℝ) := by
  have h := squared_speed 5 (2/5) 10 (5/2) v w I (by norm_num) (by norm_num) hI hroll he
  norm_num at h
  have hs : (Real.sqrt (100/3:ℝ))^2=100/3 := Real.sq_sqrt (by norm_num)
  have hp : 0≤Real.sqrt (100/3:ℝ) := Real.sqrt_nonneg _
  have e : (v-Real.sqrt (100/3:ℝ))*(v+Real.sqrt (100/3:ℝ))=0 := by nlinarith only [h,hs]
  have ez : v=Real.sqrt (100/3:ℝ) := by
    rcases mul_eq_zero.mp e with a|a
    · linarith
    · linarith [show 0<Real.sqrt (100/3:ℝ) from Real.sqrt_pos.2 (by norm_num)]
  refine ⟨ez,?_,?_⟩
  · by_contra! H; nlinarith
  · by_contra! H; nlinarith

#print axioms squared_speed
#print axioms answer
end PhysicsPilot.Range0001_0050.N0006
