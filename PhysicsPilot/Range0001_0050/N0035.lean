import Mathlib.Tactic
/-! AAPT PhysicsBowl 2026 Q12 p.4. Two blocks, ideal massless inextensible rope,
frictionless table; horizontal F on the first. Newton laws encode equal a.
Masses m,n kilograms, force F, tension T newtons, acceleration a m/s².
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=4 -/
namespace PhysicsPilot.Range0001_0050.N0035
theorem closedForm (m n F T a : ℝ) (hm : 0<m) (hn : 0<n)
    (h1 : F-T=m*a) (h2 : T=n*a) :
    a=F/(m+n) ∧ T=n*F/(m+n) := by
  have hsum : 0<m+n := by positivity
  have h : (m+n)*a=F := by nlinarith
  have ha : a=F/(m+n) := (eq_div_iff hsum.ne').2 (by linarith)
  refine ⟨ha,?_⟩
  rw [h2,ha,mul_div_assoc]
theorem source (m F T a : ℝ) (_hm : 0<m) (h1 : F-T=m*a) (h2 : T=3*m*a) :
    T=3*F/4 := by linarith
#print axioms closedForm
#print axioms source
end PhysicsPilot.Range0001_0050.N0035
