import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic
/-! AAPT 2023 PhysicsBowl Q26 p.6. Ideal harmonic lattice oscillation model,
angular velocity 2πf, speed magnitude 2πfA |sin phase|. Exact maximum and
source bracket for frequency 2e12 Hz, amplitude 1.1e-11 m.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=6 -/
namespace PhysicsPilot.Range0051_0100.N0069
noncomputable def speed (f A θ:ℝ):ℝ := 2*Real.pi*f*A*|Real.sin θ|
theorem maximum (f A:ℝ) (hf:0<f) (hA:0<A) :
    (∀ θ, speed f A θ≤2*Real.pi*f*A) ∧
    speed f A (Real.pi/2)=2*Real.pi*f*A := by
  constructor
  · intro θ
    unfold speed
    have hp:0≤2*Real.pi*f*A := by positivity
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hp
  · simp [speed,Real.sin_pi_div_two]
theorem answer : 137.5<2*Real.pi*(2*10^12)*(11/10^12:ℝ) ∧
    2*Real.pi*(2*10^12)*(11/10^12:ℝ)<138.5 := by
  constructor <;> nlinarith [Real.pi_gt_d4,Real.pi_lt_d4]
#print axioms maximum
#print axioms answer
end PhysicsPilot.Range0051_0100.N0069
