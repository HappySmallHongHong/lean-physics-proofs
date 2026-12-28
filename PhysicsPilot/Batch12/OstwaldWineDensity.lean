import Mathlib.Tactic
/-! Sensors 17 (2017) 2340 Eq4. Capillary Ostwald instrument K>0,
dynamic viscosity η=K*t*ρ. Positive time and density. Time-only order
can reverse when densities differ; exact crossover. -/
namespace PhysicsBatch12.OstwaldWineDensity
theorem crossover (K t1 t2 rho1 rho2 : ℝ) (hK:0<K) (ht1:0<t1)
    (_ht2:0<t2) (_hr1:0<rho1) (hr2:0<rho2) :
    (K*t1*rho1 < K*t2*rho2 ↔ rho1/rho2<t2/t1) := by
  rw [div_lt_div_iff₀ hr2 ht1]
  constructor <;> intro h
  · by_contra! hn
    nlinarith [mul_nonneg (le_of_lt hK) (sub_nonneg.mpr hn)]
  · nlinarith [mul_pos hK (sub_pos.mpr h)]
theorem reversal_witness : (2:ℝ)<3 ∧ (2:ℝ)*2>3*1 := by norm_num
#print axioms crossover
#print axioms reversal_witness
end PhysicsBatch12.OstwaldWineDensity
