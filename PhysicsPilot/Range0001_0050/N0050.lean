import Mathlib.Tactic
/-! AAPT PhysicsBowl 2024 Q31, p.7. Ideal steady planar wall heat conduction,
uniform material, no contact resistance, conductivity 0.1 W/(m K), area10 m²,
thickness0.02 m, temperature difference10 K. Fourier balance is model assumption.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=7 -/
namespace PhysicsPilot.Range0001_0050.N0050
theorem heatRate (K A L hot cold P:ℝ) (hL:0<L)
    (hlaw:P*L=K*A*(hot-cold)) : P=K*A*(hot-cold)/L := (eq_div_iff hL.ne').2 hlaw
theorem answer (P:ℝ) (hlaw:P*(2/100)=(1/10)*10*(20-10)) : P=500 := by linarith
theorem doubled_thickness (K A L Δ P P2:ℝ) (hL:0<L)
    (h1:P*L=K*A*Δ) (h2:P2*(2*L)=K*A*Δ) : P2=P/2 := by
  apply (mul_left_cancel₀ hL.ne')
  nlinarith
#print axioms heatRate
#print axioms answer
#print axioms doubled_thickness
end PhysicsPilot.Range0001_0050.N0050
