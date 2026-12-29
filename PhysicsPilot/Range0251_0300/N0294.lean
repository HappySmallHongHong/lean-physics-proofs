import Mathlib.Tactic
/- Source: https://www.cs.columbia.edu/CAVE/publications/pdfs/Oren_SIGGRAPH94.pdf
Oren and Nayar 1994 SIGGRAPH §4.4 Eq30 qualitative rendering model.
Let x=σ²≥0. c=cos azimuth difference, g=sin α tan β≥0. Abstract scalar
normalized reflectance; simplified model omits interreflections. -/
namespace PhysicsPilot.Range0251_0300.N0294
noncomputable def A (x : ℝ) := 1-(1/2)*x/(x+33/100)
noncomputable def B (x : ℝ) := (45/100)*x/(x+9/100)
noncomputable def shade (x c g : ℝ) := A x+B x*max 0 c*g
theorem smooth_limit (c g : ℝ) : shade 0 c g=1 := by norm_num [shade,A,B]
theorem coefficient_bounds (x : ℝ) (hx:0≤x) :
    1/2<A x ∧ A x≤1 ∧ 0≤B x ∧ B x<45/100 := by
  have h1:0<x+33/100:=by positivity
  have h2:0<x+9/100:=by positivity
  have hA : (1/2:ℝ)*x/(x+33/100)<1/2 := (div_lt_iff₀ h1).2 (by linarith)
  have hB : (45/100:ℝ)*x/(x+9/100)<45/100 := (div_lt_iff₀ h2).2 (by linarith)
  unfold A B
  exact ⟨by linarith,by have h:=div_nonneg (by positivity : 0≤(1/2:ℝ)*x) h1.le;linarith,
         by positivity,hB⟩
theorem direct_alignment (x c d g : ℝ) (hx:0≤x) (hg:0≤g) (hcd:c≤d) :
    shade x c g≤shade x d g := by
  have hb:0≤B x:=(coefficient_bounds x hx).2.2.1
  unfold shade
  exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le_max_left 0 hcd) hb) hg) _
#print axioms smooth_limit
#print axioms coefficient_bounds
#print axioms direct_alignment
end PhysicsPilot.Range0251_0300.N0294
