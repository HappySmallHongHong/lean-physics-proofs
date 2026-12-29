import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0133
-- AAPT 2019 Q39 p8: sound speed 340m/s, frequency 680Hz; first minimum
-- follows from the diagram separation 0.750m and assumed wavelength 0.5m. Path difference increases from 0.25 to 0.50m. Fixed perpendicular leg 1m.
theorem first_order_shift (x y : ℝ) (hx : 0≤x) (hy : 0≤y)
    (h1 : x^2+1=(1.25:ℝ)^2) (h2 : y^2+1=(1.5:ℝ)^2) :
    x=0.75 ∧ 0.36<y-x ∧ y-x<0.37 := by
  have h : (x-0.75)*(x+0.75)=0 := by nlinarith
  have he : x=0.75 := by
    rcases mul_eq_zero.mp h with h | h <;> linarith
  have hlo : 1.11<y := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤1.11+y by linarith)]
  have hhi : y<1.12 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤y+1.12 by linarith)]
  exact ⟨he, by linarith, by linarith⟩
#print axioms first_order_shift
end PhysicsPilot.Range0101_0150.N0133
