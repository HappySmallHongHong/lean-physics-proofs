import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/2079-6439/9/12/84
Fibers 9(12)84 Appendix A.7 EqA19 and A21, positive mean free path λ, positive diameter d, abstract normalized diffusion correction. No filter design/operating parameters. -/
namespace PhysicsPilot.Range0251_0300.N0263
noncomputable def correction (l d : ℝ) := 1+l/d*(234/100+105/100*Real.exp (-(39/100)*d/l))
noncomputable def diffusion (K l d : ℝ) := K*correction l d/d
theorem correction_gt_one (l d : ℝ) (hl:0<l) (hd:0<d) : 1<correction l d := by
  unfold correction
  have h : 0<l/d*(234/100+105/100*Real.exp (-(39/100)*d/l)) := by positivity
  linarith
theorem smaller_larger_correction (l d e : ℝ) (hl:0<l) (hd:0<d) (hde:d<e) :
    correction l e<correction l d := by
  have he:0<e := lt_trans hd hde
  have hr : l/e<l/d := div_lt_div_of_pos_left hl hd hde
  have hx : Real.exp (-(39/100)*e/l)<Real.exp (-(39/100)*d/l) := by
    apply Real.exp_lt_exp.mpr
    apply (div_lt_div_of_pos_right _ hl)
    linarith
  unfold correction
  have hy : 234/100+105/100*Real.exp (-(39/100)*e/l) <
       234/100+105/100*Real.exp (-(39/100)*d/l) := by linarith
  have hm := mul_lt_mul hr hy.le (by positivity : 0<234/100+105/100*Real.exp (-(39/100)*e/l))
    (by positivity : 0≤l/d)
  linarith
theorem smaller_larger_diffusion (K l d e : ℝ) (hK:0<K) (hl:0<l) (hd:0<d) (hde:d<e) :
    diffusion K l e<diffusion K l d := by
  have he:0<e := lt_trans hd hde
  have hcd:0<correction l d := lt_trans (by norm_num) (correction_gt_one l d hl hd)
  have hce:0<correction l e := lt_trans (by norm_num) (correction_gt_one l e hl he)
  unfold diffusion
  calc K*correction l e/e < K*correction l d/e :=
     div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (smaller_larger_correction l d e hl hd hde) hK) he
     _ < K*correction l d/d := div_lt_div_of_pos_left (mul_pos hK hcd) hd hde
#print axioms correction_gt_one
#print axioms smaller_larger_correction
#print axioms smaller_larger_diffusion
end PhysicsPilot.Range0251_0300.N0263
