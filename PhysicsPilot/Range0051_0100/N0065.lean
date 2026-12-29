import Mathlib.Tactic
/-! AAPT PhysicsBowl 2023 Q17, p.5. Geometric optics of an ideal point source
on horizontal ground, height 6m, person 1.8m, constant walking speed 7m/s.
Similar triangles are explicit. The tip-speed follows over positive time.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=5 -/
namespace PhysicsPilot.Range0051_0100.N0065
theorem shadow (H h u v t : ℝ) (hH : 0<H-h) (ht : 0<t)
    (geom : H*(v-u)*t=h*v*t) : v=H*u/(H-h) := by
  apply (eq_div_iff hH.ne').2
  apply (mul_right_cancel₀ ht.ne')
  nlinarith [geom]
theorem answer (v t : ℝ) (ht:0<t) (geom:6*(v-7)*t=1.8*v*t) : v=10 := by
  have he:=shadow 6 1.8 7 v t (by norm_num) ht geom
  norm_num at he
  exact he
#print axioms shadow
#print axioms answer
end PhysicsPilot.Range0051_0100.N0065
