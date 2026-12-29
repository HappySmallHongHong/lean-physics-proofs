import Mathlib.Tactic
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2013.pdf#page=6
AAPT PhysicsBowl 2013 Q23 p6, answer D. Passive classroom disk kinematics, fixed r and positive angular acceleration, rest initially; F squared from orthogonal tangential/radial components. -/
namespace PhysicsPilot.Range0201_0250.N0247
theorem force_square (m r a t w u v F : ℝ)
    (hw : w=a*t) (hu : u=r*a) (hv : v=r*w^2)
    (hF : F^2=m^2*(u^2+v^2)) :
    F^2=m^2*r^2*(a^2+a^4*t^4) := by
  rw [hF,hu,hv,hw]; ring
theorem increasing_square (m r a s t : ℝ) (hm:0<m) (hr:0<r) (ha:0<a)
    (hs:0≤s) (hst:s<t) :
    m^2*r^2*(a^2+a^4*s^4)<m^2*r^2*(a^2+a^4*t^4) := by
  have h := pow_lt_pow_left₀ hst hs (by norm_num : 4 ≠ 0)
  exact mul_lt_mul_of_pos_left (add_lt_add_left (mul_lt_mul_of_pos_left h (by positivity : 0<a^4)) _) (by positivity)
theorem exam (F : ℝ) (hn:0≤F)
    (h : F^2=(11/1000:ℝ)^2*(3/10)^2*((9/2)^2+(9/2)^4*(1/3)^4)) :
    165/10000<F ∧ F<167/10000 := by
  norm_num at h
  constructor
  · by_contra! hle
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hle)]
  · by_contra! hge
    nlinarith [sq_nonneg (F-167/10000)]
#print axioms force_square
#print axioms increasing_square
#print axioms exam
end PhysicsPilot.Range0201_0250.N0247
