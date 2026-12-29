import Mathlib.Tactic
/-! J. Manuf. Mater. Process. 9 (2025) 73, Eq.(3) WLF logarithmic relaxation shift near
polymer glass-transition range. https://www.mdpi.com/2504-4494/9/3/73
shift denotes log10(a), as labeled in source table, not a itself.
d=T−T_ref, positive C1,C2. Only branch C2+d>0; mathematical fit not validation. -/
namespace PhysicsPilot.Range0101_0150.N0116
noncomputable def shift (C1 C2 d : ℝ) : ℝ := -C1*d/(C2+d)
theorem zero_reference (C1 C2:ℝ) (_hC2:0<C2) : shift C1 C2 0=0 := by simp [shift]
theorem difference (C1 C2 d e : ℝ) (hd:C2+d≠0) (he:C2+e≠0) :
    shift C1 C2 d-shift C1 C2 e=C1*C2*(e-d)/((C2+d)*(C2+e)) := by
  unfold shift
  field_simp; ring
theorem decreasing (C1 C2 d e : ℝ) (h1:0<C1) (h2:0<C2) (hd:0<C2+d) (he:0<C2+e) (hde:d<e) :
    shift C1 C2 e<shift C1 C2 d := by
  have h := difference C1 C2 d e (ne_of_gt hd) (ne_of_gt he)
  have hp:0<C1*C2*(e-d)/((C2+d)*(C2+e)) := div_pos (mul_pos (mul_pos h1 h2) (sub_pos.mpr hde)) (mul_pos hd he)
  linarith
theorem inverse (C1 C2 d y : ℝ) (hd:C2+d≠0) (hy:C1+y≠0) (h:y=shift C1 C2 d) :
    d= -C2*y/(C1+y) := by
  unfold shift at h
  field_simp at h
  apply (eq_div_iff hy).2
  nlinarith
#print axioms zero_reference
#print axioms difference
#print axioms decreasing
#print axioms inverse
end PhysicsPilot.Range0101_0150.N0116
