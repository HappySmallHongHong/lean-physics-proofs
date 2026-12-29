import Mathlib.Tactic
/-! AAPT PhysicsBowl 2026 Q42 p.9. Ideal lifting hoist, rigid pulley R (m),
inertia I (kg m²), hanging load M (kg), motor torque tau, non-slipping rope,
upward sign convention, force T. We deduce the given torque relation
and exact angular acceleration under these model assumptions.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=9 -/
namespace PhysicsPilot.Range0001_0050.N0039
theorem torque (M R I g tau T a alpha : ℝ) (hforce : T-M*g=M*a)
    (hrot : tau-T*R=I*alpha) :
    tau-M*(g+a)*R=I*alpha := by
  linear_combination hrot+R*hforce
theorem accel (M R I g tau T a alpha : ℝ) (hM : 0<M) (_hR : 0<R) (hI : 0<I)
    (hforce : T-M*g=M*a) (hrot : tau-T*R=I*alpha) (hkin : a=R*alpha) :
    alpha=(tau-M*g*R)/(I+M*R^2) := by
  have hh := torque M R I g tau T a alpha hforce hrot
  have hd : 0<I+M*R^2 := by positivity
  apply (eq_div_iff hd.ne').2
  rw [hkin] at hh
  linear_combination -hh
#print axioms torque
#print axioms accel
end PhysicsPilot.Range0001_0050.N0039
