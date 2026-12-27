import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! Remote Sens 10(7)1116 Eqs2,4–5: ideal fixed positive Pmax, alpha and surface light; at exact log(100)/k euphotic depth light is I0/100. For identical chlorophyll/daylight scaling, saturation response at depth lies strictly below surface; exact 1% irradiance, not 1% carbon production. -/
namespace PhysicsPilot.Batch10.OceanEuphoticPhotosynthesis
noncomputable def response (P α I : ℝ) := P*(1-Real.exp (-α*I/P))
theorem photosynthesis (P α I k : ℝ) (hP : 0<P) (ha : 0<α) (hI : 0<I) (hk : 0<k) :
    let light := I*Real.exp (-k*(Real.log 100/k))
    light=I/100 ∧ 0<response P α light ∧ response P α light<response P α I := by
  dsimp
  have h : -k*(Real.log 100/k)= -Real.log 100 := by field_simp; ring
  have hlight : I*Real.exp (-k*(Real.log 100/k))=I/100 := by
    rw [h,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<100)]
    ring
  rw [hlight]
  refine ⟨rfl,?_⟩
  have h₁ : -α*(I/100)/P<0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (by positivity)) hP
  have h₂ : -α*I/P< -α*(I/100)/P := by
    apply (div_lt_div_iff_of_pos_right hP).2
    nlinarith [mul_pos ha hI]
  have e₁ : Real.exp (-α*(I/100)/P)<1 := by simpa using Real.exp_lt_exp.mpr h₁
  have e₂ := Real.exp_lt_exp.mpr h₂
  unfold response
  exact ⟨mul_pos hP (by linarith),mul_lt_mul_of_pos_left (by linarith) hP⟩
#print axioms photosynthesis
end PhysicsPilot.Batch10.OceanEuphoticPhotosynthesis
