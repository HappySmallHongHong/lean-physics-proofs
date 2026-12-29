import Mathlib

/- Source: https://www.aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2009_Exam.pdf#page=8
Energy in an ideal rolling uniform cylinder and horizontal spring; no-slip assumption. -/
namespace PhysicsPilot.Range0301_0350.N0329
noncomputable section

theorem speed_square (m k x v : ℝ) (hm : 0 < m)
  (h : k*x^2/2=m*v^2/2+(m/2)*v^2/2) :
  v^2 = 2*k*x^2/(3*m) := by
  apply (eq_div_iff (by positivity : 3*m ≠ 0)).2
  nlinarith
theorem source_interval (v : ℝ) (hv : 0≤v)
  (h : (4:ℝ)*1^2/2=2*v^2/2+(2/2)*v^2/2) :
  1.15<v ∧ v<1.16 := by
  have he := speed_square 2 4 1 v (by norm_num) h
  norm_num at he
  constructor
  · by_contra! hn
    nlinarith [mul_self_le_mul_self hv hn]
  · by_contra! hn
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1.16) hn]

end
#print axioms speed_square
#print axioms source_interval
end PhysicsPilot.Range0301_0350.N0329
