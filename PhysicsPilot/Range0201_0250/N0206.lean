import Mathlib.Tactic
/-! AAPT 2015 Q19 p5. Helium ideal gas; P=101325 Pa, R=8.31 J/(mol K), 
T=400K, molar mass .004kg/mol. Positive amount and volume; density in kg/m³. -/
namespace PhysicsPilot.Range0201_0250.N0206
theorem helium_density (n V rho : ℝ) (hn : 0<n) (_hV : 0<V)
    (hgas : 101325*V=n*(831/100)*400) (hm : rho*V=n*(4/1000)) :
    rho = 101325*(4/1000)/((831/100)*400) ∧ 0.12<rho ∧ rho<0.123 := by
  have hv : V = n*(831/100)*400/101325 := by linarith
  rw [hv] at hm
  have he : n * (rho*((831/100)*400/101325) - 4/1000) = 0 := by nlinarith
  have hz := (mul_eq_zero.mp he).resolve_left (ne_of_gt hn)
  constructor
  · linarith
  · constructor <;> linarith
#print axioms helium_density
end PhysicsPilot.Range0201_0250.N0206
