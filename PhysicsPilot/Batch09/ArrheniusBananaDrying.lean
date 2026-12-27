import Mathlib.Tactic
namespace PhysicsPilot.Batch09.ArrheniusBananaDrying
-- https://www.mdpi.com/2227-9717/11/6/1771 Eqs20,21; q=E/R in consistent units,
-- e.g. source Eq21 q=1000 Ea/R for its stated mixed units; temperature in Kelvin.
theorem two_temperature (D0 q T1 T2 D1 D2 : ℝ)
    (hD0 : 0<D0) (ht1 : 0<T1) (ht2 : T1<T2)
    (h1 : D1=D0*Real.exp (-q/T1)) (h2 : D2=D0*Real.exp (-q/T2)) :
    Real.log (D2/D1)=q*(T2-T1)/(T1*T2) ∧
    q=Real.log (D2/D1)*(T1*T2)/(T2-T1) := by
  have ht20 : 0<T2 := by linarith
  have hD1 : 0<D1 := by rw [h1]; positivity
  have hD2 : 0<D2 := by rw [h2]; positivity
  have hl : Real.log (D2/D1)=q*(T2-T1)/(T1*T2) := by
    rw [Real.log_div hD2.ne' hD1.ne',h2,h1,Real.log_mul hD0.ne' (Real.exp_pos _).ne',Real.log_mul hD0.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    field_simp
    ring
  refine ⟨hl,?_⟩
  rw [hl]
  field_simp [ne_of_gt (sub_pos.mpr ht2)]
#print axioms two_temperature
end PhysicsPilot.Batch09.ArrheniusBananaDrying
