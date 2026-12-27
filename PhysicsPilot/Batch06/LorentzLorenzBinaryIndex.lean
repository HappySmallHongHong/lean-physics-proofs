import Mathlib.Tactic

/-! Liquids 2 (2022) 432, Eq (6); DOI 10.3390/liquids2040025. Binary volume-fraction Lorentz–Lorenz approximation at fixed constituent indices. https://www.mdpi.com/2673-8015/2/4/25 -/
namespace PhysicsBatch06.LorentzLorenzBinaryIndex
noncomputable def LL (n:ℝ):ℝ := (n^2-1)/(n^2+2)
theorem difference (u v:ℝ) :
    LL v-LL u=3*(v^2-u^2)/((u^2+2)*(v^2+2)) := by
  unfold LL
  field_simp [show u^2+2≠0 by positivity,show v^2+2≠0 by positivity]
  ring
theorem strict_index (u v:ℝ) (hu:0≤u) (h:u<v) : LL u<LL v := by
  have hs:u^2<v^2 := by nlinarith
  have hsp:0<v^2-u^2 := sub_pos.mpr hs
  have hp:0<3*(v^2-u^2)/((u^2+2)*(v^2+2)) := by positivity
  rw [← difference u v] at hp
  linarith
theorem fraction (n n₁ n₂ f:ℝ) (hne:LL n₁≠LL n₂)
    (model:LL n=f*LL n₁+(1-f)*LL n₂) :
    f=(LL n-LL n₂)/(LL n₁-LL n₂) := by
  apply (eq_div_iff (sub_ne_zero.mpr hne)).2
  linarith
theorem bounded_index (n n₁ n₂ f:ℝ) (hn:0≤n) (h₁:0≤n₁) (h₂:n₁≤n₂)
    (hf:0≤f) (hf':f≤1) (model:LL n=f*LL n₁+(1-f)*LL n₂) :
    n₁≤n ∧ n≤n₂ := by
  have h12:LL n₁≤LL n₂ := by
    rcases eq_or_lt_of_le h₂ with h|h
    · rw [h]
    · exact (strict_index n₁ n₂ h₁ h).le
  have hlo:LL n₁≤LL n := by nlinarith [mul_nonneg (sub_nonneg.mpr hf') (sub_nonneg.mpr h12)]
  have hhi:LL n≤LL n₂ := by nlinarith [mul_nonneg hf (sub_nonneg.mpr h12)]
  constructor <;> by_contra! hh
  · exact (not_lt_of_ge hlo) (strict_index n n₁ hn hh)
  · exact (not_lt_of_ge hhi) (strict_index n₂ n (by linarith) hh)
#print axioms difference
#print axioms strict_index
#print axioms fraction
#print axioms bounded_index
end PhysicsBatch06.LorentzLorenzBinaryIndex
