import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Passive toy sticking rod-end model with fixed pivot; conservation of angular momentum about pivot. -/
-- Primary source: https://aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2008_Exam.pdf#page=8
namespace PhysicsPilot.Range0301_0350.N0349
noncomputable section

theorem final_speed (m l v u : ℝ) (hm : 0<m) (hl : 0<l)
 (h : m*v*l=((2*m)*l^2/3)*(u/l)+m*u*l) : u=3*v/5 := by
  field_simp [ne_of_gt hl] at h
  have hh : (m*l^2)*(u-3*v/5)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))
theorem energy_fraction (m l v u : ℝ) (hm : 0<m) (hl : 0<l) (hv : v≠0)
 (h : m*v*l=((2*m)*l^2/3)*(u/l)+m*u*l) :
  (((2*m)*l^2/3)*(u/l)^2/2+m*u^2/2)/(m*v^2/2)=3/5 := by
  rw [final_speed m l v u hm hl h]
  field_simp [ne_of_gt hm,ne_of_gt hl,hv]
  ring

end
#print axioms final_speed
#print axioms energy_fraction
end PhysicsPilot.Range0301_0350.N0349
