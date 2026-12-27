import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Energies16(20)7154 Eqs5,6 dry-air viscosity and conductivity Sutherland
fits with common T0>0, Sλ194K,Sμ115K. Normalized ratio cancels shared power;
conditional comparison to reference, not flow or thermal safety prediction. -/
namespace PhysicsBatch11.SutherlandCabinTransportRatio
noncomputable def normalized (T T0 S : ℝ) := ((T0+S)/(T+S))*Real.rpow (T/T0) (3/2)
theorem relative_ratio (T T0 Sl Sm : ℝ) (hT : 0<T) (hT0 : 0<T0)
    (hSm : 0<Sm) (hS : Sm<Sl) :
    normalized T T0 Sl/normalized T T0 Sm = ((T0+Sl)*(T+Sm))/((T+Sl)*(T0+Sm)) ∧
    (1<normalized T T0 Sl/normalized T T0 Sm ↔ T0<T) := by
  have hSl : 0<Sl := lt_trans hSm hS
  have h1 : 0<T+Sl := by positivity
  have h2 : 0<T+Sm := by positivity
  have h3 : 0<T0+Sm := by positivity
  have hp : 0<Real.rpow (T/T0) (3/2) := Real.rpow_pos_of_pos (div_pos hT hT0) _
  have he : normalized T T0 Sl/normalized T T0 Sm = ((T0+Sl)*(T+Sm))/((T+Sl)*(T0+Sm)) := by
    unfold normalized; field_simp [h1.ne',h2.ne',h3.ne',hp.ne'];ring
  refine ⟨he,?_⟩
  rw [he,lt_div_iff₀ (mul_pos h1 h3)]
  have hd : (T0+Sl)*(T+Sm)-(T+Sl)*(T0+Sm)=(Sl-Sm)*(T-T0) := by ring
  constructor
  · intro h
    have hpos : 0<(Sl-Sm)*(T-T0) := by linarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr hS)).1 hpos)
  · intro h
    have hp2 := mul_pos (sub_pos.mpr hS) (sub_pos.mpr h)
    linarith
#print axioms relative_ratio
end PhysicsBatch11.SutherlandCabinTransportRatio
