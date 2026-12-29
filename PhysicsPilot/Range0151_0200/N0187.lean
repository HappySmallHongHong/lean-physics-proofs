import Mathlib.Tactic
/-! AAPT 2016 Q20 p5. Uniform 10m plank, pivot center, left and right masses at
5m and 4m initially; both shifted toward pivot by 2m. Ideal static moments,
left-heavy torque strictly positive (left side initially moves down). -/
namespace PhysicsPilot.Range0151_0200.N0187
theorem shifted (m1 m2 g : ℝ) (hm1 : 0<m1) (hg : 0<g)
    (hbal : 5*m1=4*m2) :
    m2=5*m1/4 ∧ g*(3*m1-2*m2)=g*m1/2 ∧ 0<g*(3*m1-2*m2) := by
  have h : m2=5*m1/4 := by linarith
  rw [h]; refine ⟨rfl,?_,?_⟩
  · ring
  · have := mul_pos hg hm1; nlinarith
theorem witness : (5:ℝ)*4=4*5 ∧ 0<10*(3*4-2*5 : ℝ) := by norm_num
#print axioms shifted
#print axioms witness
end PhysicsPilot.Range0151_0200.N0187
