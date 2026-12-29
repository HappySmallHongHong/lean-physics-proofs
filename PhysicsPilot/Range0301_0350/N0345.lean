import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
/-! AAPT 2008 Q14–15: abstract classroom half-turn CCW at constant speed.
Endpoint coordinates P=(R,0), Q=(-R,0); tangents (0,v),(0,-v).
Only endpoint averages and ideal half-turn time, not apparatus. -/
-- Primary source: https://aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2008_Exam.pdf#page=3
namespace PhysicsPilot.Range0301_0350.N0345

noncomputable def aveVel (R T : ℝ) : ℝ × ℝ := ((-R-R)/T, (0-0)/T)
noncomputable def aveAcc (v T : ℝ) : ℝ × ℝ := ((0-0)/T, (-v-v)/T)

theorem components (R v T : ℝ) (hR : 0<R) (hv : 0<v) (hT : 0<T) :
    aveVel R T = (-2*R/T,0) ∧ aveAcc v T = (0,-2*v/T) ∧
    (aveVel R T).1 < 0 ∧ (aveAcc v T).2 < 0 := by
  have h1 : aveVel R T = (-2*R/T,0) := by
    unfold aveVel; congr 1 <;> ring
  have h2 : aveAcc v T = (0,-2*v/T) := by
    unfold aveAcc; congr 1 <;> ring
  exact ⟨h1,h2,by rw [h1]; exact div_neg_of_neg_of_pos (by linarith) hT,
    by rw [h2]; exact div_neg_of_neg_of_pos (by linarith) hT⟩

theorem orthogonality_magnitudes (R v T : ℝ) (hR : 0<R) (hv : 0<v) (hT : 0<T) :
    let V := aveVel R T
    let A := aveAcc v T
    V.1*A.1+V.2*A.2=0 ∧
    V.1^2+V.2^2=(2*R/T)^2 ∧ A.1^2+A.2^2=(2*v/T)^2 := by
  dsimp only
  obtain ⟨h1,h2,_,_⟩ := components R v T hR hv hT
  rw [h1,h2]
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem half_turn (R v T : ℝ) (hR : 0<R) (hv : 0<v)
    (ht : T=Real.pi*R/v) :
    -(aveVel R T).1 / v = 2/Real.pi ∧
    -(aveAcc v T).2 = 2*v^2/(Real.pi*R) := by
  have hT : 0<T := by rw [ht]; positivity
  obtain ⟨h1,h2,_,_⟩ := components R v T hR hv hT
  rw [h1,h2,ht]
  dsimp
  constructor <;> field_simp [ne_of_gt hR,ne_of_gt hv,Real.pi_ne_zero] <;> ring

#print axioms components
#print axioms orthogonality_magnitudes
#print axioms half_turn
end PhysicsPilot.Range0301_0350.N0345
