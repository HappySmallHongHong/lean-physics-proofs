import Mathlib.Tactic
/-! AAPT PhysicsBowl 2021 Q33 p.8: uniform physical pendulum rods, visual diagram has 12
equal intervals, suspension points at 2/12 and 3/12 from the top, hence center offsets L/3 and L/4.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=8
Small-angle model T²=C*(L²/12+d²)/d; common C=4π²/g. -/
namespace PhysicsPilot.Range0101_0150.N0111
theorem conjugate (L d e : ℝ) (hd : 0<d) (he : 0<e)
    (h : d*e=L^2/12) :
    (L^2/12+d^2)/d=(L^2/12+e^2)/e := by
  rw [← h]
  field_simp
  ring
theorem diagram_equal (L C T1 T2 : ℝ) (hL : 0<L) (h1 : 0<T1) (h2 : 0<T2)
    (s1 : T1^2=C*((L^2/12+(L/3)^2)/(L/3)))
    (s2 : T2^2=C*((L^2/12+(L/4)^2)/(L/4))) :
    T1/T2=1 := by
  have h := conjugate L (L/3) (L/4) (by positivity) (by positivity) (by ring)
  have hs : T1^2=T2^2 := by rw [s1,s2,h]
  have ht : T1=T2 := by nlinarith
  rw [ht,div_self (ne_of_gt h2)]
#print axioms conjugate
#print axioms diagram_equal
end PhysicsPilot.Range0101_0150.N0111
