import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! Nanomaterials 12(9)1522 Eqs8–9: T=A exp(-B L/λ^4), positive constants, fixed specimen thickness, λ>0. Two wavelength readings give normalized optical-depth ratio and cross-product invariant; no claim beyond Rayleigh fit. -/
namespace PhysicsPilot.Batch10.RayleighAerogelTransmission
theorem two_wavelength (A B L l r T U : ℝ) (hA : 0<A) (hB : 0<B) (hL : 0<L)
    (hl : 0<l) (hr : 0<r)
    (hT : T=A*Real.exp (-B*L/l^4)) (hU : U=A*Real.exp (-B*L/r^4)) :
    0<T ∧ T<A ∧ l^4*Real.log (T/A)=r^4*Real.log (U/A) := by
  have h₁ : T/A=Real.exp (-B*L/l^4) := by rw [hT]; field_simp
  have h₂ : U/A=Real.exp (-B*L/r^4) := by rw [hU]; field_simp
  have hneg : -B*L/l^4<0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hB) hL) (by positivity)
  have he : Real.exp (-B*L/l^4)<1 := by simpa using (Real.exp_lt_exp.mpr hneg)
  refine ⟨by rw [hT]; positivity,by rw [hT]; nlinarith,?_⟩
  rw [h₁,h₂,Real.log_exp,Real.log_exp]
  field_simp
  ring
#print axioms two_wavelength
end PhysicsPilot.Batch10.RayleighAerogelTransmission
