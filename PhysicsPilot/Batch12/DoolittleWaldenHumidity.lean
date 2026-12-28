import Mathlib.Tactic
/-! Nanomaterials 9 (2019) 749 Eqs1–3: fixed temperature,
f_j=f0+e(M_j-M0). Doolittle ln viscosity and Walden log conductivity
(convert both base-10 logarithms by common ln10). Positive slope parameters.
Log-space algebra only; no sensing performance claim. -/
namespace PhysicsBatch12.DoolittleWaldenHumidity
theorem response (f0 e M0 M1 M2 f1 f2 A B k alpha v1 v2 s1 s2 : ℝ)
    (he:0<e) (hM:M1<M2) (hf1:0<f1) (hf2:0<f2)
    (hB:0<B) (ha:0<alpha)
    (h1:f1=f0+e*(M1-M0)) (h2:f2=f0+e*(M2-M0))
    (hv1:v1=A+B*(1/f1-1)) (hv2:v2=A+B*(1/f2-1))
    (hs1:s1=k-alpha*v1) (hs2:s2=k-alpha*v2) :
    s2-s1=alpha*B*e*(M2-M1)/(f1*f2) ∧ s1<s2 := by
  have hf : f2-f1=e*(M2-M1) := by nlinarith
  have hd : (1/f1-1/f2)=(f2-f1)/(f1*f2) := by field_simp [ne_of_gt hf1,ne_of_gt hf2]
  have hs : s2-s1=alpha*B*(1/f1-1/f2) := by rw [hs1,hs2,hv1,hv2]; ring
  rw [hd,hf] at hs
  have h : s2-s1=alpha*B*e*(M2-M1)/(f1*f2) := by rw [hs]; ring
  refine ⟨h,?_⟩
  have hp : 0<alpha*B*e*(M2-M1)/(f1*f2) :=
    div_pos (mul_pos (mul_pos (mul_pos ha hB) he) (sub_pos.mpr hM)) (mul_pos hf1 hf2)
  linarith
#print axioms response
end PhysicsBatch12.DoolittleWaldenHumidity
