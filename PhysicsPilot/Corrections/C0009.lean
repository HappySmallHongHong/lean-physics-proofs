import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Jin, Zhang, Mujumdar, Foods 13 (2024) 197, §2.15 p.9,
DOI 10.3390/foods13020197. The PDF Eq. (17) prints a/M_m rather
than a/M_eq and its subsequent parameter recovery uses inconsistent
coefficient positions. Corrected identities follow by expanding
the denominator of the valid Eq. (16). No claim about actual fitted data. -/
namespace PhysicsPilot.Corrections.C0009
noncomputable def moisture (M C K a : ℝ) :=
  M*C*K*a/((1-K*a)*(1-K*a+C*K*a))
noncomputable def coeffA (M C K : ℝ) := -(C-1)*K/(M*C)
noncomputable def coeffB (M C : ℝ) := (C-2)/(M*C)
noncomputable def coeffD (M C K : ℝ) := 1/(M*C*K)

theorem corrected_linearization (M C K a : ℝ)
    (hM : 0<M) (hC : 0<C) (hK : 0<K) (ha : 0<a) (h : K*a<1) :
    a/moisture M C K a =
      coeffA M C K*a^2+coeffB M C*a+coeffD M C K := by
  have hx : 0<1-K*a := by linarith
  have h' : 0<1-K*a+C*K*a := add_pos hx (by positivity)
  unfold moisture coeffA coeffB coeffD
  field_simp [ne_of_gt hM,ne_of_gt hC,ne_of_gt hK,ne_of_gt ha,ne_of_gt hx,ne_of_gt h']
  ring

theorem corrected_recovery (M C K : ℝ) (hM : 0<M) (hC : 0<C) (hK : 0<K) :
    coeffD M C K*K^2+coeffB M C*K+coeffA M C K=0 ∧
    1/(coeffB M C+2*coeffD M C K*K)=M ∧
    coeffB M C/(coeffD M C K*K)+2=C := by
  unfold coeffD coeffB coeffA
  have hden : (C-2)/(M*C)+2*(1/(M*C*K))*K=1/M := by
    field_simp [ne_of_gt hM,ne_of_gt hC,ne_of_gt hK]
    ring
  refine ⟨?_,?_,?_⟩
  · field_simp [ne_of_gt hM,ne_of_gt hC,ne_of_gt hK]
    ring
  · rw [hden]
    simp
  · field_simp [ne_of_gt hM,ne_of_gt hC,ne_of_gt hK]

theorem printed_denominator_and_root_fail :
    (1/2:ℝ)/1 ≠ coeffA 1 2 (1/2)*(1/2)^2+coeffB 1 2*(1/2)+coeffD 1 2 (1/2) ∧
    coeffA 1 2 (1/2)*(1/2)^2+coeffB 1 2*(1/2)+coeffD 1 2 (1/2)≠0 ∧
    1/(coeffB 1 2+2*coeffA 1 2 (1/2)*(1/2))≠1 := by
  norm_num [coeffA,coeffB,coeffD]

theorem printed_C_recovery_fails :
    coeffB 1 3/(coeffA 1 3 (1/2)*(1/2))+2≠3 := by
  norm_num [coeffA,coeffB]

#print axioms corrected_linearization
#print axioms corrected_recovery
#print axioms printed_denominator_and_root_fail
#print axioms printed_C_recovery_fails
end PhysicsPilot.Corrections.C0009
