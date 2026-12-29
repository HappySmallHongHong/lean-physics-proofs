import Mathlib.Tactic
/-! AAPT PhysicsBowl 2022 Q37, p.8. Abstract constant-acceleration textbook model: after 2 s reaction, residual gap 6 m and relative closing speed 4 m/s. Simultaneous braking interval, grazing minimum. Not a real driving recommendation.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=8 -/
namespace PhysicsPilot.Range0051_0100.N0092
noncomputable def gap (a s:ℝ):ℝ := 6-4*s+(a-2)*s^2/2
theorem grazing (a s:ℝ) (_h : 0<s) (first:gap a s=0) (relative:4=(a-2)*s) :
    a=10/3 ∧ s=3 := by
  unfold gap at first
  have hp : (a-2)*s^2 = 4*s := by calc
    (a-2)*s^2 = ((a-2)*s)*s := by ring
    _ = 4*s := by rw [← relative]
  have hs:s=3 := by linarith
  rw [hs] at relative
  exact ⟨by linarith,hs⟩
theorem gap_square (s:ℝ) : gap (10/3) s= (2/3)*(s-3)^2 := by unfold gap; ring
theorem minimum : (∀ s:ℝ, 0≤gap (10/3) s) ∧ gap (10/3) 3=0 :=
    ⟨fun s => by rw [gap_square]; positivity,by rw [gap_square]; norm_num⟩
theorem reaction_data :
    (10+20*2-2*2^2/2-20*2:ℝ)=6 ∧ 20-(20-2*2:ℝ)=4 := by norm_num
theorem reaching_minimum_before_stops :
    (20-2*(2+3):ℝ)=10 ∧ 20-(10/3:ℝ)*3=10 := by norm_num
#print axioms reaction_data
#print axioms reaching_minimum_before_stops
#print axioms gap_square
#print axioms grazing
#print axioms minimum
end PhysicsPilot.Range0051_0100.N0092
