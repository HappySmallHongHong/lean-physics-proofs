import Mathlib.Tactic
/-! AAPT PhysicsBowl 2022 Q28, p.6. Diagram: initial 600 mm before spring, then 120 mm compression. Ideal work-energy, constant kinetic friction and horizontal floor. B nearest offered value.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=6 -/
namespace PhysicsPilot.Range0051_0100.N0088
theorem coefficient (m v k x d μ g : ℝ) (hm:0<m) (hg:0<g) (hd:0<d+x)
    (energy:m*v^2/2=k*x^2/2+μ*m*g*(d+x)) :
    μ=(m*v^2-k*x^2)/(2*m*g*(d+x)) := by
  apply (eq_div_iff (show 2*m*g*(d+x)≠0 by positivity)).2
  linarith
theorem answer (μ:ℝ) (energy:50*3^2/2=20000*(0.12:ℝ)^2/2+μ*50*10*(0.60+0.12)) :
    μ=0.225 ∧ abs (μ-0.230) < abs (μ-0.245) ∧ abs (μ-0.230) < abs (μ-0.125) ∧
    abs (μ-0.230) < abs (μ-0.280) ∧ abs (μ-0.230) < abs (μ-0.315) := by
  have h := coefficient 50 3 20000 0.12 0.60 μ 10 (by norm_num) (by norm_num) (by norm_num) energy
  norm_num at h
  rw [h]
  norm_num [abs_of_nonneg (show 0≤(1/200:ℝ) by norm_num), abs_of_nonneg (show 0≤(1/50:ℝ) by norm_num), abs_of_nonneg (show 0≤(1/10:ℝ) by norm_num), abs_of_nonneg (show 0≤(11/200:ℝ) by norm_num), abs_of_nonneg (show 0≤(9/100:ℝ) by norm_num)]
#print axioms coefficient
#print axioms answer
end PhysicsPilot.Range0051_0100.N0088
