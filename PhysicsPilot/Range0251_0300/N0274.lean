import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: Saffman–Delbrück 1975 PNAS 72, 3111–3113, Eq8 (p3112)
https://web.mit.edu/voigtlab/BP205/Week1/Delbruck_membranediffusion.pdf#page=3
The preceding p3111 identifies Euler's constant approximately as 0.5772.
Membranes 13(5)492 Eq2 (https://www.mdpi.com/2077-0375/13/5/492)
instead prints 0.5572. This file uses a general offset gamma and contrasts
those two decimal values exactly, without identifying 0.5772 with the exact
Euler–Mascheroni constant. Positive fixed A,K,r; abstract ideal diffusion
model, not empirical validation or biological protocol. -/
namespace PhysicsPilot.Range0251_0300.N0274
noncomputable def D (A K gamma r : ℝ) := A*(Real.log (K/r)-gamma)
theorem radius_change (A K gamma r s : ℝ) (hK:0<K) (hr:0<r) (hs:0<s) :
    D A K gamma r-D A K gamma s=A*Real.log (s/r) := by
  unfold D
  rw [Real.log_div hK.ne' hr.ne',Real.log_div hK.ne' hs.ne',Real.log_div hs.ne' hr.ne']
  ring
theorem positive_domain (A K gamma r : ℝ) (hA:0<A) (hK:0<K) (hr:0<r) :
    0<D A K gamma r ↔ r<K/Real.exp gamma := by
  unfold D
  rw [mul_pos_iff_of_pos_left hA,sub_pos,← Real.exp_lt_exp,Real.exp_log (div_pos hK hr)]
  rw [lt_div_iff₀ hr,lt_div_iff₀ (Real.exp_pos _),mul_comm]
theorem printed_decimal_difference (A K r : ℝ) :
    D A K (5572/10000) r-D A K (5772/10000) r=A/50 := by
  unfold D
  ring
theorem printed_decimal_boundary_larger (K : ℝ) (hK:0<K) :
    K/Real.exp (5772/10000)<K/Real.exp (5572/10000) := by
  exact div_lt_div_of_pos_left hK (Real.exp_pos _) (Real.exp_lt_exp.mpr (by norm_num))
#print axioms radius_change
#print axioms positive_domain
#print axioms printed_decimal_difference
#print axioms printed_decimal_boundary_larger
end PhysicsPilot.Range0251_0300.N0274
