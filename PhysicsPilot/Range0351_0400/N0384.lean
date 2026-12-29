import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Abstract MathWorks sone2phon implementation, not a literal ISO standard or exposure guidance. -/
-- Primary source: https://www.mathworks.com/help/audio/ref/sone2phon.html
namespace PhysicsPilot.Range0351_0400.N0384
noncomputable section

def phon (s : ℝ) := if s<1 then 40*s^(0.35:ℝ) else 40+10*(Real.log s/Real.log 2)
theorem join : phon 1=40 := by norm_num [phon]
theorem lower (s : ℝ) (hs : 0<s) (h1 : s<1) : 0<phon s ∧ phon s<40 := by
  unfold phon
  rw [if_pos h1]
  have hh := Real.rpow_lt_rpow hs.le h1 (show (0:ℝ)<0.35 by norm_num)
  rw [Real.one_rpow] at hh
  exact ⟨by positivity,by linarith⟩
theorem upper (s : ℝ) (hs : 1<s) : 40<phon s := by
  unfold phon
  rw [if_neg (by linarith : ¬s<1)]
  have hp := div_pos (Real.log_pos hs) (Real.log_pos (by norm_num : (1:ℝ)<2))
  linarith
theorem increasing : StrictMonoOn phon (Set.Ioi 0) := by
  intro s hs t ht hst
  by_cases h1 : s<1
  · by_cases h2 : t<1
    · unfold phon; rw [if_pos h1,if_pos h2]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hs) hst (by norm_num)) (by norm_num)
    · rcases eq_or_lt_of_le (le_of_not_gt h2) with h|h
      · rw [←h,join]; exact (lower s hs h1).2
      · exact lt_trans (lower s hs h1).2 (upper t h)
  · unfold phon; rw [if_neg h1,if_neg (by linarith : ¬t<1)]
    have hl := Real.strictMonoOn_log hs ht hst
    have h := div_lt_div_of_pos_right hl (Real.log_pos (by norm_num : (1:ℝ)<2))
    linarith

theorem lower_inverse (s : ℝ) (hs : 0<s) (h1 : s<1) : (phon s/40)^((1:ℝ)/0.35)=s := by
  unfold phon
  rw [if_pos h1, mul_div_cancel_left₀ _ (by norm_num : (40:ℝ)≠0),←Real.rpow_mul hs.le]
  norm_num [Real.rpow_one]
theorem upper_inverse (s : ℝ) (hs : 1≤s) : Real.exp ((phon s-40)/10*Real.log 2)=s := by
  unfold phon
  rw [if_neg (not_lt_of_ge hs)]
  have h : (40+10*(Real.log s/Real.log 2)-40)/10*Real.log 2=Real.log s := by
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
    ring
  rw [h,Real.exp_log (by linarith)]

end
#print axioms lower_inverse
#print axioms upper_inverse
#print axioms join
#print axioms lower
#print axioms upper
#print axioms increasing
end PhysicsPilot.Range0351_0400.N0384
