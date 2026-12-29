import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Passive digital photo tone curve with the original squared white parameter. -/
-- Primary source: https://web.tecgraf.puc-rio.br/~scuri/inf1378/pub/reinhard.pdf#page=3
namespace PhysicsPilot.Range0351_0400.N0376
noncomputable section

def tone (L w : ℝ) := L*(1+L/w^2)/(1+L)
theorem white (w : ℝ) (hw : 0<w) : tone w w=1 := by
  unfold tone
  field_simp [ne_of_gt hw, show 1+w≠0 by linarith]
  ring
theorem increasing_L (x y w : ℝ) (hx : 0≤x) (hxy : x<y) (hw : 0<w) : tone x w<tone y w := by
  unfold tone
  have hy : 0≤y := by linarith
  apply (div_lt_div_iff₀ (by linarith : 0<1+x) (by linarith : 0<1+y)).mpr
  have h1 := mul_pos (sub_pos.mpr hxy) (show 0<w^2+x+y+x*y by positivity)
  have h2 : 0<w^2 := by positivity
  apply (mul_lt_mul_right h2).mp
  have he : (x*(1+x/w^2)*(1+y))*w^2=(x*(w^2+x)*(1+y)) := by field_simp
  have hf : (y*(1+y/w^2)*(1+x))*w^2=(y*(w^2+y)*(1+x)) := by field_simp
  rw [he,hf]
  nlinarith
theorem at_most_white_iff (L w : ℝ) (hL : 0≤L) (hw : 0<w) : tone L w≤1 ↔ L≤w := by
  unfold tone
  rw [div_le_iff₀ (by linarith : 0<1+L)]
  have hw2 : 0<w^2 := by positivity
  constructor <;> intro h
  · by_contra! hbad
    have hh : L^2>w^2 := by nlinarith [mul_pos (sub_pos.mpr hbad) (show 0<L+w by linarith)]
    have he : L*(1+L/w^2)*w^2=L*w^2+L^2 := by field_simp; ring
    have hmul := mul_le_mul_of_nonneg_right h hw2.le
    rw [he] at hmul
    nlinarith
  · have hh : L^2≤w^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤L+w by linarith)]
    apply (mul_le_mul_right hw2).mp
    have he : L*(1+L/w^2)*w^2=L*w^2+L^2 := by field_simp; ring
    rw [he]
    nlinarith
theorem decreasing_white (L w W : ℝ) (hL : 0<L) (hw : 0<w) (hW : w<W) : tone L W<tone L w := by
  unfold tone
  have hs : w^2<W^2 := by nlinarith [mul_pos (sub_pos.mpr hW) (show 0<W+w by linarith)]
  have hh := div_lt_div_of_pos_left hL (show 0<w^2 by positivity) hs
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hL) (by positivity)

end
#print axioms white
#print axioms increasing_L
#print axioms at_most_white_iff
#print axioms decreasing_white
end PhysicsPilot.Range0351_0400.N0376
