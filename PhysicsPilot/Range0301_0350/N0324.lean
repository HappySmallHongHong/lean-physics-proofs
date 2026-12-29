import Mathlib.Tactic
/- Source: https://www.mdpi.com/2075-4701/6/6/129
Metals 6(6)129 Table2 Eq15, Chong relative viscosity for glass-bead suspensions.
   Normalized volume fraction x=phi/phi_m in [0,1), pure mathematical form. -/
namespace PhysicsPilot.Range0301_0350.N0324
noncomputable def ratio (x : ℝ) := (1+(3/4:ℝ)*(x/(1-x)))^2
theorem endpoint : ratio 0=1 := by norm_num [ratio]
theorem increasing (x y : ℝ) (hx:0≤x) (hxy:x<y) (hy:y<1) : ratio x<ratio y := by
  unfold ratio
  have h1:0<1-x:=by linarith
  have h2:0<1-y:=by linarith
  have h: x/(1-x)<y/(1-y):=by
    apply (div_lt_div_iff₀ h1 h2).2
    nlinarith
  have hp:0≤x/(1-x):=by positivity
  have hq:0≤y/(1-y):=div_nonneg (by linarith) h2.le
  nlinarith [mul_pos (by linarith : 0<(3/4:ℝ)*(y/(1-y)-x/(1-x)))
    (by linarith : 0<2+(3/4:ℝ)*(x/(1-x)+y/(1-y)))]
theorem rational_form (x : ℝ) (hx:x<1) : ratio x=((1-x/4)/(1-x))^2 := by
  unfold ratio
  congr 1
  field_simp [show 1-x≠0 by linarith]
  ring
#print axioms endpoint
#print axioms increasing
#print axioms rational_form
end PhysicsPilot.Range0301_0350.N0324
