import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/- Source: https://www.mdpi.com/2073-8994/13/8/1376
Symmetry 13(8)1376 Eq3, normalized Guggenheim–Katayama tension law x=1−T/Tc, exponent 11/9. Source notes limitations for mixtures. No material operation. -/
namespace PhysicsPilot.Range0251_0300.N0279
noncomputable def sigma (A Tc T : ℝ) := A*(1-T/Tc)^(11/9:ℝ)
theorem slope (A Tc T : ℝ) (hTc:0<Tc) (hT:T<Tc) :
    HasDerivAt (sigma A Tc) (-A*(11/9:ℝ)/Tc*(1-T/Tc)^(2/9:ℝ)) T := by
  have hbase : 0<1-T/Tc := sub_pos.mpr ((div_lt_iff₀ hTc).2 (by simpa using hT))
  have h := (hasDerivAt_const T (1:ℝ)).sub ((hasDerivAt_id T).div_const Tc)
  have hd := (h.rpow_const (Or.inl hbase.ne') (p:=11/9)).const_mul A
  convert hd using 1
  simp only [id_eq,one_div,zero_sub]
  rw [show (11/9:ℝ)-1=2/9 by norm_num]
  ring
theorem decreases (A Tc T U : ℝ) (hA:0<A) (hTc:0<Tc) (hTU:T<U) (hU:U<Tc) :
    sigma A Tc U < sigma A Tc T := by
  have h1:0≤1-U/Tc := sub_nonneg.mpr ((div_le_iff₀ hTc).2 (by simpa using hU.le))
  have h2:1-U/Tc<1-T/Tc := sub_lt_sub_left (div_lt_div_of_pos_right hTU hTc) _
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow h1 h2 (by norm_num)) hA
#print axioms slope
#print axioms decreases
end PhysicsPilot.Range0251_0300.N0279
