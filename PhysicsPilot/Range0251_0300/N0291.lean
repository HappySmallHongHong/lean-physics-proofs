import Mathlib.Tactic
/- Source: https://www.mdpi.com/2072-4292/11/16/1945
Remote Sensing 11(16)1945 Eqs1,2; original Huete (1988) https://www.sciencedirect.com/science/article/pii/003442578890106X soil-adjusted
vegetation index. Abstract reflectances N,R≥0 and soil offset L≥0. -/
namespace PhysicsPilot.Range0251_0300.N0291
noncomputable def savi (N R L : ℝ) := (1+L)*(N-R)/(N+R+L)
theorem adjustment_difference (N R L M : ℝ) (h1:0<N+R+L) (h2:0<N+R+M) :
    savi N R M-savi N R L=(M-L)*(N-R)*(N+R-1)/((N+R+L)*(N+R+M)) := by
  unfold savi
  field_simp [h1.ne',h2.ne']
  ring
theorem equal_when_total_one (N R L : ℝ) (hs:N+R=1) (hL:0≤L) :
    savi N R L=N-R := by
  have h:0<N+R+L:=by linarith
  unfold savi
  apply (div_eq_iff h.ne').2
  rw [hs]
  ring
theorem adjustment_direction (N R L M : ℝ) (_hN:0≤N) (hR:0≤R) (hLR:R<N)
    (hL:0≤L) (hLM:L<M) (hs:N+R<1) : savi N R M<savi N R L := by
  have h1:0<N+R+L:=by linarith
  have h2:0<N+R+M:=by linarith
  have hd:=adjustment_difference N R L M h1 h2
  have hneg : (M-L)*(N-R)*(N+R-1)/((N+R+L)*(N+R+M))<0 := by
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hLM) (sub_pos.mpr hLR)) (sub_neg.mpr hs)) (mul_pos h1 h2)
  linarith
#print axioms adjustment_difference
#print axioms equal_when_total_one
#print axioms adjustment_direction
end PhysicsPilot.Range0251_0300.N0291
