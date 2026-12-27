import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! Processes 8(12)1658 Table2 Eq9: modified Henderson equilibrium moisture model with positive a,c and T+b. At fixed humidity, derive exponent-scaled invariant across temperatures. RH is fraction in (0,1). -/
namespace PhysicsPilot.Batch10.HendersonPalmKernel
noncomputable def emc (a b c T RH : ℝ) :=
  (-Real.log (1-RH)/(a*(T+b))) ^ (1/c)
theorem scaled (a b c T RH : ℝ) (ha : 0<a) (hc : 0<c) (hT : 0<T+b)
    (hRH : 0<RH) (hRH1 : RH<1) :
    (a*(T+b))*(emc a b c T RH)^c = -Real.log (1-RH) := by
  unfold emc
  have hlog : 0 < -Real.log (1-RH) := by
    have := Real.log_neg (by linarith : 0<1-RH) (by linarith : 1-RH<1)
    linarith
  rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hc.ne',Real.rpow_one]
  field_simp
  ring
theorem invariance (a b c T U RH : ℝ) (ha : 0<a) (hc : 0<c) (hT : 0<T+b)
    (hU : 0<U+b) (hRH : 0<RH) (hRH1 : RH<1) :
    (T+b)*(emc a b c T RH)^c=(U+b)*(emc a b c U RH)^c := by
  have h₁ := scaled a b c T RH ha hc hT hRH hRH1
  have h₂ := scaled a b c U RH ha hc hU hRH hRH1
  have h : a*((T+b)*(emc a b c T RH)^c-(U+b)*(emc a b c U RH)^c)=0 := by nlinarith
  have := (mul_eq_zero.mp h).resolve_left ha.ne'
  linarith
#print axioms scaled
#print axioms invariance
end PhysicsPilot.Batch10.HendersonPalmKernel
