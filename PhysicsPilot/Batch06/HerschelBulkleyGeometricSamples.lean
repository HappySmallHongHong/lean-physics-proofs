import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Foods 10 (2021) 663 Eq (1), textbook positive shear-rate branch of the empirical food rheology yield-power model. Exact noise-free identification using three geometrically spaced rates; no swallowing-safety claim. https://www.mdpi.com/2304-8158/10/3/663 -/
namespace PhysicsBatch06.HerschelBulkleyGeometricSamples
noncomputable def stress (τ k n g:ℝ):ℝ := τ+k*g^n
theorem three_stresses (τ k n g r:ℝ) (hg:0<g) (hr:0<r) :
    stress τ k n (r*g)-stress τ k n g=k*g^n*(r^n-1) ∧
    stress τ k n (r*(r*g))-stress τ k n (r*g)=k*g^n*r^n*(r^n-1) := by
  unfold stress
  rw [Real.mul_rpow hr.le hg.le,Real.mul_rpow hr.le (mul_nonneg hr.le hg.le)]
  rw [Real.mul_rpow hr.le hg.le]
  constructor <;> ring
theorem exponent_ratio (τ k n g r:ℝ) (hg:0<g) (hk:0<k) (hr:1<r) (hn:0<n) :
    (stress τ k n (r*(r*g))-stress τ k n (r*g)) /
     (stress τ k n (r*g)-stress τ k n g)=r^n := by
  have hr0:0<r := by linarith
  obtain ⟨h₁,h₂⟩:=three_stresses τ k n g r hg hr0
  have hn1:1<r^n := by
    have h := Real.rpow_lt_rpow (show 0≤(1:ℝ) by norm_num) hr hn
    simpa using h
  have hrp:0<r^n-1 := sub_pos.mpr hn1
  have hgp:0<g^n := Real.rpow_pos_of_pos hg _
  have hp:0<k*g^n*(r^n-1) := by positivity
  rw [h₁,h₂]
  apply (div_eq_iff hp.ne').2
  ring
theorem exact_exponent (τ k n g r:ℝ) (hg:0<g) (hk:0<k) (hr:1<r) (hn:0<n) :
    Real.log ((stress τ k n (r*(r*g))-stress τ k n (r*g)) /
     (stress τ k n (r*g)-stress τ k n g)) / Real.log r=n := by
  rw [exponent_ratio τ k n g r hg hk hr hn,Real.log_rpow (by linarith)]
  apply (div_eq_iff (Real.log_pos hr).ne').2
  rfl
#print axioms three_stresses
#print axioms exponent_ratio
#print axioms exact_exponent
end PhysicsBatch06.HerschelBulkleyGeometricSamples
