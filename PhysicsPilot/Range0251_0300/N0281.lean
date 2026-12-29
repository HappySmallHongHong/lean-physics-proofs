import Mathlib.Tactic
/- Source: https://academic.oup.com/mnras/article/531/1/84/7659376
Universe 9(12)501 §17 (https://www.mdpi.com/2218-1997/9/12/501); MNRAS 531(1)84 Eqs6 and17 observational relation with variable slope; approximate empirical fourth-power Tully–Fisher luminosity relation. Conditional exact model L=K v^4 and ideal flux inverse-square with common positive proportionality. Distance squared relationship for two galaxies, no instrument control. -/
namespace PhysicsPilot.Range0251_0300.N0281
theorem distance_ratio (K C v u r s F G : ℝ) (hK:0<K) (hC:0<C)
    (hv:0<v) (hu:0<u) (_hr:0<r) (hs:0<s)
    (hF:F=C*(K*v^4)/r^2) (hG:G=C*(K*u^4)/s^2) :
    r^2/s^2=(v/u)^4*(G/F) := by
  rw [hF,hG]
  field_simp [hK.ne',hC.ne',hv.ne',hu.ne',_hr.ne',hs.ne']
  ring
theorem equal_flux (K C v u r s F : ℝ) (hK:0<K) (hC:0<C)
    (hv:0<v) (hu:0<u) (hr:0<r) (hs:0<s)
    (hF:F=C*(K*v^4)/r^2) (hG:F=C*(K*u^4)/s^2) :
    r/s=(v/u)^2 := by
  have hFpos:0<F := by rw [hF]; positivity
  have hh:=distance_ratio K C v u r s F F hK hC hv hu hr hs hF hG
  rw [div_self hFpos.ne',mul_one] at hh
  have he : (r/s)^2=((v/u)^2)^2 := by rw [div_pow,hh]; ring
  have ha : 0<r/s:=div_pos hr hs
  have hb : 0<(v/u)^2 := by positivity
  nlinarith [sq_nonneg (r/s-(v/u)^2)]
#print axioms distance_ratio
#print axioms equal_flux
end PhysicsPilot.Range0251_0300.N0281
