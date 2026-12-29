import Mathlib

/- Source: https://www.aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2009_Exam.pdf#page=6
Ideal gas isobaric expansion then isochoric cooling; heat counterexamples in monatomic specialization. -/
namespace PhysicsPilot.Range0301_0350.N0327
noncomputable section

def change (p v q w : ℝ) : Prop := 0<p ∧ 0<v ∧ 0<q ∧ q*w<p*w ∧ v<w
def heat (p v q w : ℝ) := (3/2)*(q*w-p*v)+p*(w-v)
theorem required (p v q w : ℝ) (h : change p v q w) : q<p ∧ v<w := by
  rcases h with ⟨hp,hv,hq,hcool,hexpand⟩
  exact ⟨(mul_lt_mul_right (lt_trans hv hexpand)).mp hcool,hexpand⟩
theorem variable_temperature :
  (change 1 1 (1/4) 2 ∧ (1/4:ℝ)*2<1) ∧
  (change 1 1 (1/2) 2 ∧ (1/2:ℝ)*2=1) ∧
  (change 1 1 (3/4) 2 ∧ 1<(3/4:ℝ)*2) := by norm_num [change]
theorem variable_heat :
  (change 1 1 (3/4) 2 ∧ 0<heat 1 1 (3/4) 2) ∧
  (change 1 1 (1/8) 2 ∧ heat 1 1 (1/8) 2<0) := by norm_num [change,heat]

end
#print axioms required
#print axioms variable_temperature
#print axioms variable_heat
end PhysicsPilot.Range0301_0350.N0327
