import Mathlib.Tactic
/- Source: https://link.springer.com/article/10.1186/s41476-016-0019-3
Measurement to radius of Newton's ring fringes using polar coordinate transform,
doi:10.1186/s41476-016-0019-3, approximate squared radius spacing; compare
spherical sag geometry from Slovak University of Technology Newton Rings
teaching notes Fig7.2 (https://www.sjf.stuba.sk/buxus/docs/katedry/Fyzika/Lichardova/25_Newton_Rings.pdf#page=5). Assume normal incidence dark order h=mλ/2 and
exact sphere relation r²+(R−h)²=R². Pure geometry, not apparatus guidance. -/
namespace PhysicsPilot.Range0301_0350.N0303
theorem exact_sag_correction (R l m h r : ℝ) (he:h=m*l/2)
    (hs:r^2+(R-h)^2=R^2) : r^2=R*m*l-(m*l)^2/4 := by
  rw [he] at hs
  nlinarith
theorem strict_parabolic_overestimate (R l m h r : ℝ) (hl:0<l) (hm:0<m)
    (he:h=m*l/2) (hs:r^2+(R-h)^2=R^2) : r^2<R*m*l := by
  rw [exact_sag_correction R l m h r he hs]
  have h:0<(m*l)^2/4:=by positivity
  linarith
theorem spacing_correction (R l m n h k r s : ℝ) (hm:h=m*l/2) (hn:k=n*l/2)
    (hr:r^2+(R-h)^2=R^2) (hs:s^2+(R-k)^2=R^2) :
    s^2-r^2=(n-m)*l*(R-(n+m)*l/4) := by
  rw [exact_sag_correction R l m h r hm hr,exact_sag_correction R l n k s hn hs]
  ring
#print axioms exact_sag_correction
#print axioms strict_parabolic_overestimate
#print axioms spacing_correction
end PhysicsPilot.Range0301_0350.N0303
