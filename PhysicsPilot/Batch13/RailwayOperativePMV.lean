import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Energies 14 (2021) 1996 Eqs26–27 fixed thermal comfort regression, Celsius and positive transfer coefficients. Pure model inequality, not actual personalized comfort prediction. -/
namespace PhysicsBatch13.RailwayOperativePMV

noncomputable def operative (c r Ta Tr : ℝ) := (c*Ta+r*Tr)/(c+r)
noncomputable def pmv (T : ℝ) := 0.174*T-3.4665
theorem exact_temperature_range (T : ℝ) :
    (-0.5≤pmv T ∧ pmv T≤0) ↔ (2.9665/0.174≤T ∧ T≤3.4665/0.174) := by
  unfold pmv
  constructor <;> intro h <;> constructor <;> norm_num at * <;> linarith [h.1,h.2]
theorem weighted_radiant_range (c r Ta Tr : ℝ) (hc:0<c) (hr:0<r) :
    (-0.5≤pmv (operative c r Ta Tr) ∧ pmv (operative c r Ta Tr)≤0) ↔
    (((c+r)*(2.9665/0.174)-c*Ta)/r≤Tr ∧ Tr≤((c+r)*(3.4665/0.174)-c*Ta)/r) := by
  rw [exact_temperature_range]
  unfold operative
  have hcr : 0<c+r := by positivity
  rw [le_div_iff₀ hcr,div_le_iff₀ hcr,div_le_iff₀ hr,le_div_iff₀ hr]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1,h.2]
#print axioms exact_temperature_range
#print axioms weighted_radiant_range

end PhysicsBatch13.RailwayOperativePMV
