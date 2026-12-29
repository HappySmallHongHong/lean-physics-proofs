import Mathlib.Tactic
/-! AAPT PhysicsBowl 2021 Q30 p.8 and official solution p.2.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-PhysicsBowl-Exam.pdf#page=8
Ideal vertical fall from rest, no air drag, constant g=10 and assumed sound speed 340 m/s;
fall time t and acoustic return time s are distinct and sum to 2.5 s. -/
namespace PhysicsPilot.Range0101_0150.N0109
theorem unique_fall_time (a c T t u : ℝ) (ha : 0<a) (hc : 0<c)
    (ht : 0≤t) (hu : 0≤u) (h1 : a*t^2=c*(T-t)) (h2 : a*u^2=c*(T-u)) :
    t=u := by
  have h : (t-u)*(a*(t+u)+c)=0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · have hp : 0<a*(t+u)+c := by positivity
    linarith
theorem exam (t s h : ℝ) (ht : 0≤t) (_hs : 0≤s)
    (total : t+s=5/2) (fall : h=5*t^2) (sound : h=340*s) :
    241/100<t ∧ t<243/100 ∧ 7/100<s ∧ s<9/100 ∧ 29<h ∧ h<30 := by
  have hp : 5*t^2+340*t=850 := by nlinarith
  have hlo : 241/100<t := by
    by_contra! hn
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hn)]
  have hhi : t<243/100 := by
    by_contra! hn
    nlinarith [sq_nonneg (t-243/100)]
  have hslo : 7/100<s := by linarith
  have hshi : s<9/100 := by linarith
  have hhlo : 29<h := by
    nlinarith [sq_nonneg (t-241/100)]
  have hhhi : h<30 := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr (le_of_lt hhi))]
  exact ⟨hlo,hhi,hslo,hshi,hhlo,hhhi⟩
#print axioms unique_fall_time
#print axioms exam
end PhysicsPilot.Range0101_0150.N0109
