import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Ideal classroom pendulum released from horizontal rest, bob left of pivot; positive sine and cosine. -/
-- Primary source: https://aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2008_Exam.pdf#page=7
namespace PhysicsPilot.Range0301_0350.N0348
noncomputable section

theorem tension_per_mass (g s v2overL t : ℝ)
  (henergy : v2overL=2*g*s) (hradial : t-g*s=v2overL) : t=3*g*s := by linarith
theorem components (g s c t : ℝ) (hg : 0<g) (hs : 0<s) (hc : 0<c) (ht : t=3*g*s) :
  0<t*c ∧ (t*s-g=0 ↔ s^2=1/3) := by
  constructor
  · rw [ht]; positivity
  · rw [ht]
    constructor
    · intro h
      have h' : g*(3*s^2-1)=0 := by nlinarith
      have hz := (mul_eq_zero.mp h').resolve_left (ne_of_gt hg)
      linarith
    · intro h
      calc 3*g*s*s-g=g*(3*s^2-1) := by ring
        _=0 := by rw [h]; ring
theorem horizontal_exists (g : ℝ) (hg : 0<g) :
  ∃ s c : ℝ, 0<s ∧ 0<c ∧ s^2+c^2=1 ∧ 0<(3*g*s)*c ∧ (3*g*s)*s-g=0 := by
  let s:=Real.sqrt (1/3)
  let c:=Real.sqrt (2/3)
  have hs : 0<s := Real.sqrt_pos.2 (by norm_num)
  have hc : 0<c := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s^2=1/3 := Real.sq_sqrt (by norm_num)
  have hc2 : c^2=2/3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1,h2⟩:=components g s c (3*g*s) hg hs hc rfl
  exact ⟨s,c,hs,hc,by linarith,h1,h2.mpr hs2⟩

end
#print axioms tension_per_mass
#print axioms components
#print axioms horizontal_exists
end PhysicsPilot.Range0301_0350.N0348
