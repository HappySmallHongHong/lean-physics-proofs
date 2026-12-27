import Mathlib.Tactic
/-! Geotechnics 2(3)34 Eq18–20. Reference fully wetting and test liquid
measurements in same positive effective pore radius. Recover test contact
cosine from pressure and known tension; admissibility condition, not actual
soil pore or contact-angle measurement. -/
namespace PhysicsBatch11.JurinReferenceContactAngle
theorem recover (r sr sl pr pl c : ℝ) (hr : 0<r) (hsr : 0<sr) (hsl : 0<sl)
    (href : pr=2*sr/r) (htest : pl=2*sl*c/r) :
    0<pr ∧ c=(pl/pr)*(sr/sl) ∧
    (-1≤c ∧ c≤1 ↔ -pr*sl≤pl*sr ∧ pl*sr≤pr*sl) := by
  have hp : 0<pr := by rw [href]; positivity
  have he : c=(pl/pr)*(sr/sl) := by rw [href,htest];field_simp [hr.ne',hsr.ne',hsl.ne'];ring
  have hm : 0<pr*sl := mul_pos hp hsl
  have hcross : pl*sr=c*(pr*sl) := by rw [href,htest];ring
  rw [hcross]
  refine ⟨hp,he,?_⟩
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hl hm.le],by nlinarith [mul_le_mul_of_nonneg_right hu hm.le]⟩
  · rintro ⟨hl,hu⟩
    constructor
    · apply (mul_le_mul_right hm).mp; nlinarith
    · apply (mul_le_mul_right hm).mp; nlinarith
#print axioms recover
end PhysicsBatch11.JurinReferenceContactAngle
