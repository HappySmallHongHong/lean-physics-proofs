import Mathlib.Tactic
/-! AAPT 2015 Q38 p9. Two equal reflection phase reversals, normal incidence;
optical path 2*1.35*t in nm. Integer constructive order m and half-integer
destructive order p+1/2. The phase condition does not guarantee zero intensity. -/
namespace PhysicsPilot.Range0201_0250.N0211
theorem thickness (m p : ℤ) (t : ℝ) (ht:0<t)
    (h540:27*t=5400*(m:ℝ)) (h432:27*t=4320*(p:ℝ)+2160) :
    ∃ k : ℤ, 0≤k ∧ t=400+800*(k:ℝ) := by
  have hr : 5*(m:ℝ)=4*(p:ℝ)+2 := by linarith
  have hz : 5*m=4*p+2 := by exact_mod_cast hr
  have hm : m=2+4*(m/4) := by omega
  have hp : 0<m := by
    have h : 0<(m:ℝ) := by linarith
    exact_mod_cast h
  have hmc : (m:ℝ)=2+4*((m/4:ℤ):ℝ) := by exact_mod_cast hm
  refine ⟨m/4,by omega,?_⟩
  linarith
theorem admissible (k : ℤ) :
    (27:ℝ)*(400+800*(k:ℝ))=5400*(2+4*(k:ℝ)) ∧
    (27:ℝ)*(400+800*(k:ℝ))=4320*(2+5*(k:ℝ))+2160 := by constructor <;> ring
#print axioms thickness
#print axioms admissible
end PhysicsPilot.Range0201_0250.N0211
