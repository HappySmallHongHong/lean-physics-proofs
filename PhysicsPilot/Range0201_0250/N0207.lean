import Mathlib.Tactic
/-! AAPT 2015 Q24 p6. Normalized equal nonzero forces (gravity downward,
normal (-s,c), applied (x,y)); s,c positive sine/cosine of acute inclination.
The applied force has components along slope and outward normal (s,-1/2). -/
namespace PhysicsPilot.Range0201_0250.N0207
theorem force_direction (s c x y : ℝ) (_hs : 0<s) (_hc : 0<c)
    (htrig : s^2+c^2=1) (hforce : x^2+y^2=1)
    (hx : x-s=0) (hy : y+c-1=0) :
    c=1/2 ∧ s^2=3/4 ∧ x*c+y*s=s ∧ -x*s+y*c= -1/2 := by
  have hxe : x=s := by linarith
  have hye : y=1-c := by linarith
  subst x
  subst y
  have hce : c=1/2 := by nlinarith
  have hss : s^2=3/4 := by nlinarith [hce]
  refine ⟨hce,hss,?_,?_⟩
  · ring
  · rw [hce]
    nlinarith
#print axioms force_direction
end PhysicsPilot.Range0201_0250.N0207
