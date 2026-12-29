import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2011.pdf#page=11
AAPT PhysicsBowl 2011 Q49 p11, two equal ideal uniform beams in a
symmetric static classroom diagram. The support symmetry follows from total
vertical force and total moment balance. Left-beam horizontal force and
moment balance then give the friction magnitude, without inferring it from
the friction coefficient alone. -/
namespace PhysicsPilot.Range0251_0300.N0286
theorem symmetric_support (W NL NR b : ℝ) (hb:0<b) (hs:NL+NR=2*W) (ht:b*(NL-NR)=0) :
    NL=W ∧ NR=W := by
  have h := (mul_eq_zero.mp ht).resolve_left hb.ne'
  constructor <;> linarith
theorem left_friction (W b h C F : ℝ) (hh:0<h)
    (ht:2*h*C=W*b) (hx:F=C) : F=W*b/(2*h) := by
  apply (eq_div_iff (by positivity : 2*h≠0)).2
  nlinarith
theorem source_bound (W b h C F : ℝ) (hh:0<h) (hW:W=120)
    (hb:b=h/Real.sqrt 3) (ht:2*h*C=W*b) (hx:F=C) :
    F=20*Real.sqrt 3 ∧ 34.6<F ∧ F<34.7 ∧ F<0.76*W := by
  have hs:0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs2:(Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hf:=left_friction W b h C F hh ht hx
  rw [hW,hb] at hf
  have hcalc:F=20*Real.sqrt 3 := by
    rw [hf]
    field_simp [hh.ne',hs.ne']
    nlinarith
  rw [hcalc,hW]
  refine ⟨rfl,?_,?_,?_⟩ <;> nlinarith
#print axioms symmetric_support
#print axioms left_friction
#print axioms source_bound
end PhysicsPilot.Range0251_0300.N0286
