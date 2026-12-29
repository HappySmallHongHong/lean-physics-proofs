import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Abstract finite second-difference statistic; no practical clock or equipment modeling. -/
-- Primary source: https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication1065.pdf
namespace PhysicsPilot.Range0351_0400.N0375
noncomputable section

def dd (x : ℕ→ℝ) (i : ℕ) := x (i+2)-2*x (i+1)+x i
def statistic (x : ℕ→ℝ) (n : ℕ) (τ : ℝ) := (∑ i ∈ Finset.range n, dd x i^2)/(2*(n:ℝ)*τ^2)
theorem affine_invariance (x : ℕ→ℝ) (a b τ : ℝ) (n : ℕ) :
    statistic (fun i => x i+a+b*(i:ℝ)) n τ=statistic x n τ := by
  unfold statistic
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  unfold dd
  push_cast
  ring
theorem nonnegative (x : ℕ→ℝ) (n : ℕ) (τ : ℝ) : 0≤statistic x n τ := by
  unfold statistic
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
theorem zero_iff (x : ℕ→ℝ) (n : ℕ) (τ : ℝ) (hn : 0<n) (hτ : 0<τ) :
    statistic x n τ=0 ↔ ∀ i<n, dd x i=0 := by
  unfold statistic
  have hd : 0<2*(n:ℝ)*τ^2 := by positivity
  rw [div_eq_zero_iff]
  simp only [ne_of_gt hd, or_false, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [Finset.mem_range]

end
#print axioms affine_invariance
#print axioms nonnegative
#print axioms zero_iff
end PhysicsPilot.Range0351_0400.N0375
