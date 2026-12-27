import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Sensors 22 (2022) 5722 Eq (5), two-color optical fiber thermometry within Wien approximation. K=C2*(1/λ2−1/λ1) nonzero; both emissivities positive; positive temperature and inferred-temperature denominator. Only the conditional mathematical bias. https://www.mdpi.com/1424-8220/22/15/5722 -/
namespace PhysicsBatch06.WienRatioEmissivityBias
noncomputable def den (T e₁ e₂ K:ℝ):ℝ := 1/T+Real.log (e₁/e₂)/K
noncomputable def Tr (T e₁ e₂ K:ℝ):ℝ := 1/den T e₁ e₂ K
theorem no_bias_iff (T e₁ e₂ K:ℝ) (hT:0<T) (h₁:0<e₁) (h₂:0<e₂) (hK:K≠0)
    (hd:0<den T e₁ e₂ K) :
    Tr T e₁ e₂ K=T ↔ e₁=e₂ := by
  constructor
  · intro h
    unfold Tr at h
    have ht:= (div_eq_iff hd.ne').1 h
    unfold den at ht
    have hTinv:T*(1/T)=1 := by field_simp
    have hzero:T*(Real.log (e₁/e₂)/K)=0 := by nlinarith
    have hlog : Real.log (e₁/e₂)=0 := (div_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hT.ne')).resolve_right hK
    have hp:0<e₁/e₂ := by positivity
    have hr := Real.log_injOn_pos hp (show (0:ℝ)<1 by norm_num) (by rw [hlog,Real.log_one])
    exact (div_eq_one_iff_eq h₂.ne').1 hr
  · intro h
    simp [Tr,den,h,div_self h₂.ne']
theorem overestimate (T e₁ e₂ K:ℝ) (hT:0<T) (h₂:0<e₂) (h:e₂<e₁) (hK:K<0)
    (hd:0<den T e₁ e₂ K) : T<Tr T e₁ e₂ K := by
  have he : 1<e₁/e₂ := (lt_div_iff₀ h₂).2 (by simpa)
  have hl : 0<Real.log (e₁/e₂) := Real.log_pos he
  have hz : Real.log (e₁/e₂)/K<0 := div_neg_of_pos_of_neg hl hK
  unfold Tr
  apply (lt_div_iff₀ hd).2
  unfold den
  have hTinv:T*(1/T)=1 := by field_simp
  have hx:T*(Real.log (e₁/e₂)/K)<0 := mul_neg_of_pos_of_neg hT hz
  nlinarith
#print axioms no_bias_iff
#print axioms overestimate
end PhysicsBatch06.WienRatioEmissivityBias
