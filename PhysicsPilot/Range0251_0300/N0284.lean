import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://sites.bu.edu/efm/files/2016/02/final_WRR_vegetation_Budyko.pdf#page=1
Vegetation control on water and energy balance within the Budyko framework, Eq1.
The Fu curve relates long-time mean dimensionless evapotranspiration to climate aridity.
A conditional abstract bound, not hydrological operations or a claim of universal fit. -/
namespace PhysicsPilot.Range0251_0300.N0284
noncomputable def fraction (x w : ℝ) : ℝ := 1 + x - (1 + x^w)^(w⁻¹)
theorem strict_bounds (x w : ℝ) (hx : 0 < x) (hw : 1 < w) :
    0 < fraction x w ∧ fraction x w < x ∧ fraction x w < 1 := by
  have hw0 : 0 < w := lt_trans zero_lt_one hw
  have y0 : 0 < 1+x^w := by positivity
  have z0 : 0 < 1+x := by linarith
  have a0 : 0 < 1/(1+x) := by positivity
  have b0 : 0 < x/(1+x) := by positivity
  have a1 : 1/(1+x)<1 := (div_lt_iff₀ z0).2 (by linarith)
  have b1 : x/(1+x)<1 := (div_lt_iff₀ z0).2 (by linarith)
  have r1 := Real.rpow_lt_self_of_lt_one a0 a1 hw
  have r2 := Real.rpow_lt_self_of_lt_one b0 b1 hw
  rw [Real.div_rpow zero_le_one z0.le, Real.one_rpow] at r1
  rw [Real.div_rpow hx.le z0.le] at r2
  have r3 : 1/(1+x)^w + x^w/(1+x)^w < 1/(1+x)+x/(1+x) := add_lt_add r1 r2
  rw [← add_div, ← add_div, div_self z0.ne'] at r3
  have q : 1+x^w < (1+x)^w := by simpa using (div_lt_iff₀ (Real.rpow_pos_of_pos z0 w)).1 r3
  have upper := (Real.rpow_inv_lt_iff_of_pos y0.le z0.le hw0).2 q
  have lower1 : 1 < (1+x^w)^(w⁻¹) := by
    conv_lhs => rw [← Real.one_rpow (w⁻¹)]
    exact Real.rpow_lt_rpow zero_le_one (by have h := Real.rpow_pos_of_pos hx w; linarith) (inv_pos.mpr hw0)
  have lowerx : x < (1+x^w)^(w⁻¹) := by
    have h : x^w < 1+x^w := by linarith
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hx.le w) h (inv_pos.mpr hw0)
    rw [← Real.rpow_mul hx.le, mul_inv_cancel₀ hw0.ne', Real.rpow_one] at h2
    exact h2
  unfold fraction
  exact ⟨by linarith, by linarith, by linarith⟩
#print axioms strict_bounds
end PhysicsPilot.Range0251_0300.N0284
