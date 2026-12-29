import Mathlib.Tactic
/- Source: https://www.mdpi.com/2227-7080/2/3/115
Technologies 2(3)115 Eqs1–4, dry-air two-color distance formula and wet-air residual. Abstract passive strain metrology algebra only. -/
namespace PhysicsPilot.Range0251_0300.N0253
def optical (L a b F W : ℝ) := L*(1+a*F+b*W)
noncomputable def dry_estimate (L1 L2 a1 a2 : ℝ) := (a2*L1-a1*L2)/(a2-a1)
theorem bias (L a1 a2 b1 b2 F W : ℝ) (h : a2≠a1) :
    dry_estimate (optical L a1 b1 F W) (optical L a2 b2 F W) a1 a2 - L =
      L*W*(a2*b1-a1*b2)/(a2-a1) := by
  unfold dry_estimate optical
  field_simp [sub_ne_zero.mpr h]
  ring
theorem unbiased_iff (L a1 a2 b1 b2 F W : ℝ) (h : a2≠a1) (hL:0<L) (hW:0<W) :
    dry_estimate (optical L a1 b1 F W) (optical L a2 b2 F W) a1 a2=L ↔ a2*b1=a1*b2 := by
  have hb := bias L a1 a2 b1 b2 F W h
  constructor
  · intro he
    rw [he,sub_self] at hb
    have hn := (eq_div_iff (sub_ne_zero.mpr h)).1 hb
    have hprod : 0<L*W := mul_pos hL hW
    have hz : a2*b1-a1*b2=0 := (mul_eq_zero.mp (by linarith : L*W*(a2*b1-a1*b2)=0)).resolve_left hprod.ne'
    linarith
  · intro he
    rw [he,sub_self,mul_zero,zero_div] at hb
    linarith
#print axioms bias
#print axioms unbiased_iff
end PhysicsPilot.Range0251_0300.N0253
