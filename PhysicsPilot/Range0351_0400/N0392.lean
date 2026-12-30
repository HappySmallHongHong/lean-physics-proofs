import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://arxiv.org/pdf/astro-ph/0206228#page=4
namespace PhysicsPilot.Range0351_0400.N0392
noncomputable section

def B2 (k q : ℝ) := ((1-k)^2-q*(1+k)^2)/(1-q)
theorem admissible (k q : ℝ) (hk : 0<k) (hq : q<1) :
    0≤B2 k q ↔ q≤((1-k)/(1+k))^2 := by
  unfold B2
  rw [le_div_iff₀ (by linarith : 0<1-q),div_pow]
  rw [le_div_iff₀ (show 0<(1+k)^2 by positivity)]
  constructor <;> intro h <;> linarith
theorem decreasing (k q r : ℝ) (hk : 0<k) (hqr : q<r) (hr : r<1) : B2 k r<B2 k q := by
  unfold B2
  apply (div_lt_div_iff₀ (by linarith : 0<1-r) (by linarith : 0<1-q)).mpr
  nlinarith [mul_pos hk (sub_pos.mpr hqr)]
theorem inverse (k q : ℝ) (hk : 0<k) (hq : q<1) :
    q=((1-k)^2-B2 k q)/((1+k)^2-B2 k q) := by
  have hqn : 1-q≠0 := by linarith
  have he : (1+k)^2-B2 k q=4*k/(1-q) := by
    unfold B2
    field_simp [hqn]
    ring
  have hd : (1+k)^2-B2 k q≠0 := by rw [he]; positivity
  apply (eq_div_iff hd).mpr
  unfold B2
  field_simp [hqn]
  ring

end
#print axioms admissible
#print axioms decreasing
#print axioms inverse
end PhysicsPilot.Range0351_0400.N0392
