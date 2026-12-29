import Mathlib.Tactic
/-! AAPT PhysicsBowl 2024 Q12, exam p.4. Ideal vertical free fall from rest,
g=10 m/s², height16 m, fish at surface with evasion time0.20 s. The model assumes
constant gravity, neglects drag, and uses remaining fall time to characterize minimum sight height.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=4 -/
namespace PhysicsPilot.Range0001_0050.N0045
def heightAtWarning (T δ:ℝ) : ℝ := 16-5*(T-δ)^2
theorem threshold (T δ:ℝ) (hT:0<T) (hfall:5*T^2=16)
    (_hδ:0≤δ) (hδT:δ≤T) :
    heightAtWarning T (1/5)≤heightAtWarning T δ ↔ 1/5≤δ := by
  have hT' : 1/5<T := by
    by_contra! hh
    have hsq : T^2≤(1/5:ℝ)^2 := pow_le_pow_left₀ hT.le hh 2
    linarith
  unfold heightAtWarning
  have hp1 : 0≤T-δ := by linarith
  have hp2 : 0≤T-1/5 := by linarith
  constructor
  · intro h
    have hs : (T-δ)^2≤(T-1/5)^2 := by linarith
    have hle := (sq_le_sq₀ hp1 hp2).mp hs
    linarith
  · intro h
    have hs : (T-δ)^2≤(T-1/5)^2 := pow_le_pow_left₀ hp1 (by linarith) 2
    linarith
theorem answer (T:ℝ) (hT:0<T) (hfall:5*T^2=16) :
    heightAtWarning T (1/5)=2*T-1/5 ∧
    3.376<heightAtWarning T (1/5) ∧ heightAtWarning T (1/5)<3.378 := by
  have he : heightAtWarning T (1/5)=2*T-1/5 := by unfold heightAtWarning; nlinarith
  have hlow : 1.788<T := by
    by_contra! hh
    have hh' : T^2≤(1.788:ℝ)^2 := pow_le_pow_left₀ hT.le hh 2
    linarith
  have hhi : T<1.789 := by
    by_contra! hh
    have hh' : (1.789:ℝ)^2≤T^2 := pow_le_pow_left₀ (by norm_num) hh 2
    linarith
  exact ⟨he,by linarith,by linarith⟩
#print axioms threshold
#print axioms answer
end PhysicsPilot.Range0001_0050.N0045
