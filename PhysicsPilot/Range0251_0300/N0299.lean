import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Inv
/- Source: https://pubs.usgs.gov/wri/1999/4259/report.pdf#page=26
USGS Water-Resources Investigations Report 99-4259 Eq5, Davies ionic
activity log coefficient, normalized x=√ionic strength; positive scale A z²
is factored out. Pure mathematical shape; no chemistry procedure. -/
namespace PhysicsPilot.Range0251_0300.N0299
noncomputable def factor (x : ℝ) := x/(1+x)-(3/10)*x^2
theorem derivative (x : ℝ) (hx:0≤x) :
    HasDerivAt factor (1/(1+x)^2-(3/5)*x) x := by
  have h:0<1+x:=by positivity
  have hd:HasDerivAt (fun t:ℝ=>1+t) 1 x:=by simpa using (hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)
  have hq := (hasDerivAt_id x).div hd h.ne'
  have hp := ((hasDerivAt_id x).pow 2).const_mul (3/10)
  unfold factor
  convert hq.sub hp using 1
  simp
  field_simp [h.ne']
  ring
theorem slope_zero_unique (x y : ℝ) (hx:0≤x) (hy:0≤y)
    (hsx:1/(1+x)^2=(3/5)*x) (hsy:1/(1+y)^2=(3/5)*y) : x=y := by
  have h1:0<(1+x)^2:=by positivity
  have h2:0<(1+y)^2:=by positivity
  rcases lt_trichotomy x y with h|h|h
  · have h3:(1+x)^2<(1+y)^2:=by nlinarith
    have hc:=div_lt_div_of_pos_left zero_lt_one h1 h3
    linarith
  · exact h
  · have h3:(1+y)^2<(1+x)^2:=by nlinarith
    have hc:=div_lt_div_of_pos_left zero_lt_one h2 h3
    linarith
theorem slope_changes : 0<(1/(1+(1/2:ℝ))^2-(3/5)*(1/2)) ∧
    (1/(1+(7/10:ℝ))^2-(3/5)*(7/10))<0 := by norm_num
#print axioms derivative
#print axioms slope_zero_unique
#print axioms slope_changes
end PhysicsPilot.Range0251_0300.N0299
