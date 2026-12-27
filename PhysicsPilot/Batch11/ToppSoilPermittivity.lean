import Mathlib.Tactic
/-! Sensors20(22)6678 Eq1 empirical Topp cubic. Physical sensor use in coarse
and medium-textured soils; clay may deviate. On K∈[3,40] this formula is
strictly increasing and output lies in [0,1]. No actual sensor calibration. -/
namespace PhysicsBatch11.ToppSoilPermittivity
noncomputable def water (K : ℝ) := (-530+292*K-5.5*K^2+0.043*K^3)*10^(-4:ℤ)
theorem monotone (x y : ℝ) (_hx : 3≤x) (hxy : x<y) (_hy : y≤40) :
    water x<water y := by
  have hp : 0<y-x := by linarith
  have hs : 0<292-5.5*(x+y)+0.043*(x^2+x*y+y^2) := by
    have ha : 0≤(x-y)^2 := sq_nonneg _
    have hb : 0≤(x+y-85)^2 := sq_nonneg _
    nlinarith [sq_nonneg (x+y- (22000/258:ℝ))]
  have hmul := mul_pos hp hs
  unfold water
  norm_num
  nlinarith
theorem range (x : ℝ) (hx : 3≤x) (hy : x≤40) : 0<water x ∧ water x<1 := by
  have hl : 0<water 3 := by norm_num [water]
  have hh : water 40<1 := by norm_num [water]
  rcases hx.eq_or_lt with h|h
  · rw [←h]; exact ⟨hl,by norm_num [water]⟩
  · have hlow := monotone 3 x (by norm_num) h hy
    rcases hy.eq_or_lt with h2|h2
    · rw [h2]; exact ⟨by norm_num [water],hh⟩
    · exact ⟨lt_trans hl hlow,lt_trans (monotone x 40 hx h2 (by norm_num)) hh⟩
#print axioms monotone
#print axioms range
end PhysicsBatch11.ToppSoilPermittivity
