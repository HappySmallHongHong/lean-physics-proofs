import Mathlib.Tactic
open scoped BigOperators
/- Source: https://www.mdpi.com/2075-163X/16/8/794
Minerals 16(8)794 Eq2 Sauter mean diameter formula d32=Σ n_i d_i^3/Σ n_i d_i^2, from measured bubble sizes. Abstract finite observational weighted mean only; no process guidance. -/
namespace PhysicsPilot.Range0251_0300.N0282
noncomputable def mean {ι : Type*} [Fintype ι] (n d : ι→ℝ) :=
    (∑ i, n i*(d i)^3)/(∑ i, n i*(d i)^2)
theorem bounds {ι : Type*} [Fintype ι] (n d : ι→ℝ) (lo hi : ℝ)
    (hn:∀ i, 0≤n i) (hl:∀ i, lo≤d i) (hh:∀ i,d i≤hi) (hden:0<∑ i,n i*(d i)^2) :
    lo≤mean n d ∧ mean n d≤hi := by
  unfold mean
  constructor
  · apply (le_div_iff₀ hden).2
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      have h := mul_le_mul_of_nonneg_right (hl i) (mul_nonneg (hn i) (sq_nonneg (d i)))
      nlinarith)
  · apply (div_le_iff₀ hden).2
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      have h := mul_le_mul_of_nonneg_right (hh i) (mul_nonneg (hn i) (sq_nonneg (d i)))
      nlinarith)
theorem scale {ι : Type*} [Fintype ι] (n d : ι→ℝ) (c : ℝ) (hc:0<c)
    (hd:0<∑ i,n i*(d i)^2) : mean n (fun i => c*d i)=c*mean n d := by
  unfold mean
  simp only
  have h1 : (∑ i,n i*(c*d i)^3)=c^3*(∑ i,n i*(d i)^3) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have h2 : (∑ i,n i*(c*d i)^2)=c^2*(∑ i,n i*(d i)^2) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [h1,h2]
  field_simp [hc.ne',hd.ne']; ring
#print axioms bounds
#print axioms scale
end PhysicsPilot.Range0251_0300.N0282
