import Mathlib.Tactic
namespace PhysicsPilot.Batch09.EotvosWaterSurface
-- https://www.mdpi.com/1996-1073/17/22/5584 Eq5, constant positive molar
-- volume V and constant k idealized. Not actual surface tension fit over arbitrary T.
theorem temperature_gap (V k Tc T1 T2 g1 g2 : ℝ) (hV : 0<V) (hk : 0<k)
    (ht1 : T1<T2) (ht2 : T2<Tc)
    (h1 : g1*V^(2/3:ℝ)=k*(Tc-T1)) (h2 : g2*V^(2/3:ℝ)=k*(Tc-T2)) :
    0<g2 ∧ g2<g1 ∧ g2/g1=(Tc-T2)/(Tc-T1) := by
  have hv : 0<V^(2/3:ℝ) := Real.rpow_pos_of_pos hV _
  have hp : 0<k*(Tc-T2) := mul_pos hk (sub_pos.mpr ht2)
  have g2p : 0<g2 := pos_of_mul_pos_left (h2 ▸ hp) hv.le
  have hgap : g2*V^(2/3:ℝ)<g1*V^(2/3:ℝ) := by rw [h1,h2]; nlinarith
  have hlt := lt_of_mul_lt_mul_right hgap hv.le
  have g1p : 0<g1 := lt_trans g2p hlt
  refine ⟨g2p,hlt,(div_eq_div_iff g1p.ne' (by linarith : Tc-T1≠0)).2 ?_⟩
  apply mul_right_cancel₀ hv.ne'
  calc
    (g2*(Tc-T1))*V^(2/3:ℝ) = (g2*V^(2/3:ℝ))*(Tc-T1) := by ring
    _ = (Tc-T2)*(g1*V^(2/3:ℝ)) := by rw [h2,h1];ring
    _ = ((Tc-T2)*g1)*V^(2/3:ℝ) := by ring
#print axioms temperature_gap
end PhysicsPilot.Batch09.EotvosWaterSurface
