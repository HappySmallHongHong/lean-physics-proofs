import Mathlib.Tactic
import Mathlib.Data.Real.Pi.Bounds
/-! AAPT PhysicsBowl 2022 Q15, p.4. Ideal small-angle pendula, positive periods. Beat time for first one-cycle lead. Source 60 cm, 63 cm and g=10. Exact bracket; D the closest offered value.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=4 -/
namespace PhysicsPilot.Range0051_0100.N0085
theorem beat_time (T₁ T₂ t : ℝ) (h₁ : 0<T₁) (h₂ : T₁<T₂)
    (cycle : t/T₁-t/T₂=1) : t=T₁*T₂/(T₂-T₁) := by
  have hp : 0<T₂ := by linarith
  have hd : 0<T₂-T₁ := by linarith
  apply (eq_div_iff hd.ne').2
  field_simp [h₁.ne',hp.ne'] at cycle
  linarith
noncomputable def a : ℝ := Real.sqrt (0.06:ℝ)
noncomputable def b : ℝ := Real.sqrt (0.063:ℝ)
theorem lengths : 0.244948<a ∧ a<0.244950 ∧ 0.250997<b ∧ b<0.250999 := by
  have ha : 0≤a := Real.sqrt_nonneg _
  have hb : 0≤b := Real.sqrt_nonneg _
  have ha2 : a^2=0.06 := Real.sq_sqrt (by norm_num)
  have hb2 : b^2=0.063 := Real.sq_sqrt (by norm_num)
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith
theorem answer (t : ℝ) (lead:t/(2*Real.pi*a)-t/(2*Real.pi*b)=1) :
    t=2*Real.pi*a*b*(a+b)/0.003 ∧ 63.8<t ∧ t<63.9 := by
  obtain ⟨ha,ha',hb,hb'⟩ := lengths
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := by linarith
  have hab : a<b := by linarith
  have hp : 0<2*Real.pi := by positivity
  have he : t=(2*Real.pi*a)*(2*Real.pi*b)/(2*Real.pi*b-2*Real.pi*a) :=
    beat_time _ _ _ (by positivity) (by gcongr) lead
  have hsq : (b-a)*(a+b)=0.003 := by
    have ha2 : a^2=0.06 := Real.sq_sqrt (by norm_num)
    have hb2 : b^2=0.063 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hne : b-a≠0 := by linarith
  have hne' : 2*Real.pi*b-2*Real.pi*a≠0 := by
    have : 2*Real.pi*a<2*Real.pi*b := by gcongr
    linarith
  have ht : t=2*Real.pi*a*b*(a+b)/0.003 := by
    rw [he]
    apply (div_eq_div_iff hne' (by norm_num)).2
    have hh := congrArg (fun x : ℝ => x*(2*Real.pi)^2*a*b) hsq
    dsimp at hh
    linear_combination -hh
  refine ⟨ht,?_,?_⟩
  · rw [ht]
    calc
      (63.8:ℝ) < 2*3.141592*0.244948*0.250997*(0.244948+0.250997)/0.003 := by norm_num
      _ ≤ 2*Real.pi*a*b*(a+b)/0.003 := by gcongr; linarith [Real.pi_gt_d6]
  · rw [ht]
    calc
      2*Real.pi*a*b*(a+b)/0.003 ≤ 2*3.141593*0.244950*0.250999*(0.244950+0.250999)/0.003 := by gcongr; linarith [Real.pi_lt_d6]
      _ < 63.9 := by norm_num
#print axioms lengths
#print axioms beat_time
#print axioms answer
end PhysicsPilot.Range0051_0100.N0085
