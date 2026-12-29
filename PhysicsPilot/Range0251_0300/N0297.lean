import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
/- Source: https://academic.oup.com/mnras/article/461/1/519/2595256
MNRAS 461(1)519 Eq1 projected star-cluster number density after King 1962.
Normalize radius x=r/rc, tidal cutoff t=rt/rc. Only physical branch 0≤x≤t. -/
namespace PhysicsPilot.Range0251_0300.N0297
noncomputable def core (x : ℝ) := 1/Real.sqrt (1+x^2)
noncomputable def density (K t x : ℝ) := K*(core x-core t)^2
theorem core_decrease (x y : ℝ) (hx:0≤x) (hxy:x<y) : core y<core x := by
  have hs: x^2<y^2:=by nlinarith
  unfold core
  exact div_lt_div_of_pos_left zero_lt_one (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_lt_sqrt (by positivity) (by linarith))
theorem cutoff (K t : ℝ) : density K t t=0 := by simp [density]
theorem strict_interior (K t x y : ℝ) (hK:0<K) (hx:0≤x) (hxy:x<y) (hyt:y≤t) :
    density K t y<density K t x := by
  have hy:0≤y:=le_trans hx hxy.le
  have hyc:core t≤core y:=by rcases hyt.lt_or_eq with h|h; exact (core_decrease y t hy h).le; simp [h]
  have hc:=core_decrease x y hx hxy
  have hq := pow_lt_pow_left₀ (sub_lt_sub_right hc (core t)) (sub_nonneg.mpr hyc) (by norm_num : 2≠0)
  unfold density
  exact mul_lt_mul_of_pos_left hq hK
#print axioms core_decrease
#print axioms cutoff
#print axioms strict_interior
end PhysicsPilot.Range0251_0300.N0297
