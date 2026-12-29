import Mathlib.Tactic

/-! AAPT PhysicsBowl 2025 Q34 p.8. Equal tension T, length L and frequency.
The ideal-string dispersion law is v² μ = T; a mode n has 2Lf = nv.
The second density is four times the first. Positive density and wave speeds are explicit assumptions;
frequency/length equality is encoded by the shared 2Lf.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=8 -/
namespace PhysicsPilot.Range0001_0050.N0003

theorem modes (μ T L freq v1 v2 n1 n2 : ℝ)
    (hμ : 0 < μ) (hv1 : 0 < v1) (hv2 : 0 < v2)
    (h1 : μ*v1^2 = T) (h2 : 4*μ*v2^2 = T)
    (hf1 : 2*L*freq = n1*v1) (hf2 : 2*L*freq = n2*v2) :
    v1 = 2*v2 ∧ n2 = 2*n1 := by
  have he : μ*(v1^2-4*v2^2) = 0 := by linarith
  have hs : v1^2-4*v2^2 = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hμ)
  have hp : (v1-2*v2)*(v1+2*v2) = 0 := by nlinarith
  have h : v1 = 2*v2 := by
    rcases mul_eq_zero.mp hp with h | h <;> linarith
  refine ⟨h,?_⟩
  rw [h] at hf1
  have heq : (n2-2*n1)*v2 = 0 := by linarith
  rcases mul_eq_zero.mp heq with hh | hh
  · linarith
  · linarith

theorem contest (μ T L freq v1 v2 n2 : ℝ)
    (hμ : 0 < μ) (hv1 : 0 < v1) (hv2 : 0 < v2)
    (h1 : μ*v1^2 = T) (h2 : 4*μ*v2^2 = T)
    (hf1 : 2*L*freq = 4*v1) (hf2 : 2*L*freq = n2*v2) :
    n2 = 8 := by
  have h := (modes μ T L freq v1 v2 4 n2 hμ hv1 hv2 h1 h2 hf1 hf2).2
  linarith

#print axioms modes
#print axioms contest
end PhysicsPilot.Range0001_0050.N0003
