import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic
/-! AAPT 2023 PhysicsBowl Q49 p.10. Ideal series RLC with fixed positive
voltage, positive resistance, inductance, capacitance, increasing positive angular
frequency and decreasing positive current. Net reactance strictly increases;
a current decrease forces positive final net reactance; impedance increases and
resistive average power decreases. The phase tangent X/R strictly increases.
Conditional ideal AC model, not a circuit engineering design.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=10 -/
namespace PhysicsPilot.Range0051_0100.N0074
theorem reactance (L C w₁ w₂:ℝ) (hL:0<L) (hC:0<C)
    (hw₁:0<w₁) (hw: w₁<w₂) :
    w₁*L-1/(w₁*C)<w₂*L-1/(w₂*C) := by
  have h₁:0<w₁*C:=mul_pos hw₁ hC
  have h₂:0<w₂*C:=mul_pos (hw₁.trans hw) hC
  have hprod:w₁*C<w₂*C:=mul_lt_mul_of_pos_right hw hC
  have hi:1/(w₂*C)<1/(w₁*C):=one_div_lt_one_div_of_lt h₁ hprod
  have hl:=mul_lt_mul_of_pos_right hw hL
  linarith
theorem regime (R V L C w₁ w₂ Z₁ Z₂ I₁ I₂:ℝ)
    (hR:0<R) (_hV:0<V) (hL:0<L) (hC:0<C)
    (hw₁:0<w₁) (hw:w₁<w₂)
    (hZ₁:0<Z₁) (_hZ₂:0<Z₂) (hI₂:0<I₂) (hI:I₂<I₁)
    (h₁:Z₁^2=R^2+(w₁*L-1/(w₁*C))^2)
    (h₂:Z₂^2=R^2+(w₂*L-1/(w₂*C))^2)
    (v₁:I₁*Z₁=V) (v₂:I₂*Z₂=V) :
    Z₁<Z₂ ∧ w₁*L-1/(w₁*C)<w₂*L-1/(w₂*C) ∧
    0<w₂*L-1/(w₂*C) ∧
    (w₁*L-1/(w₁*C))/R<(w₂*L-1/(w₂*C))/R ∧
    I₂^2*R<I₁^2*R := by
  have hI₁:=hI₂.trans hI
  have hz:Z₁<Z₂ := by
    by_contra! h
    have hl:=mul_lt_mul_of_pos_right hI hZ₁
    have hh:=mul_le_mul_of_nonneg_left h hI₂.le
    linarith
  have hx:=reactance L C w₁ w₂ hL hC hw₁ hw
  have hzsq:=pow_lt_pow_left₀ hz hZ₁.le (by decide : 2≠0)
  have hx2:0<w₂*L-1/(w₂*C) := by
    by_contra! h
    have hh : -(w₂*L-1/(w₂*C))< -(w₁*L-1/(w₁*C)) := by linarith
    have hk:=pow_lt_pow_left₀ hh (neg_nonneg.mpr h) (by decide : 2≠0)
    nlinarith [h₁,h₂,hzsq,hk]
  have hp:=pow_lt_pow_left₀ hI hI₂.le (by decide : 2≠0)
  exact ⟨hz,hx,hx2,div_lt_div_of_pos_right hx hR,mul_lt_mul_of_pos_right hp hR⟩
theorem phase_and_inductive_reactance (R L C w₁ w₂:ℝ)
    (hR:0<R) (hL:0<L) (hC:0<C) (hw₁:0<w₁) (hw:w₁<w₂) :
    Real.arctan ((w₁*L-1/(w₁*C))/R) <
      Real.arctan ((w₂*L-1/(w₂*C))/R) ∧ w₁*L<w₂*L := by
  exact ⟨Real.arctan_lt_arctan (div_lt_div_of_pos_right
    (reactance L C w₁ w₂ hL hC hw₁ hw) hR), mul_lt_mul_of_pos_right hw hL⟩
#print axioms phase_and_inductive_reactance
#print axioms reactance
#print axioms regime
end PhysicsPilot.Range0051_0100.N0074
