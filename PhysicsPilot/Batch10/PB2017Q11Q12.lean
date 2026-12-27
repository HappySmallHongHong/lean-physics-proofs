import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! AAPT 2017 Q11–12 p4: block 5kg, kinetic energy strictly decreases 50→20J in 5s at constant acceleration; same direction, positive speeds. Exact endpoint sqrt bounds and average speed/magnitude acceleration enclosures. -/
namespace PhysicsPilot.Batch10.PB2017Q11Q12
theorem source (v w avg a : ℝ) (hv : 0≤v) (hw : 0≤w)
    (h1 : 5*v^2/2=50) (h2 : 5*w^2/2=20) (ha : 5*a=v-w)
    (hb : 2*avg=v+w) : 3.64<avg ∧ avg<3.66 ∧ 0.326<a ∧ a<0.330 := by
  have hvl : 4.472<v := by by_contra! h; nlinarith
  have hvu : v<4.473 := by by_contra! h; nlinarith
  have hwl : 2.828<w := by by_contra! h; nlinarith
  have hwu : w<2.829 := by by_contra! h; nlinarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
#print axioms source
end PhysicsPilot.Batch10.PB2017Q11Q12
