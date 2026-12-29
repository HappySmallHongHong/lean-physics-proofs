import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! AAPT 2017 Q42 p10: uniform rod weight W, ropes both tension W, horizontal right force at 3L/4, vertical up at tip; torque balances with center of mass at L/2. First quadrant sine/cosine; tan=2/3, exact squares. -/
namespace PhysicsPilot.Range0151_0200.N0173
theorem source (W L s c : ℝ) (hW : 0<W) (hL : 0<L) (_hs : 0<s)
    (hc : 0<c) (hunit : s^2+c^2=1)
    (ht : -W*(L/2)*c-W*(3*L/4)*s+W*L*c=0) :
    s/c=2/3 ∧ s^2=4/13 ∧ c^2=9/13 := by
  have hp : W*L*(2*c-3*s)=0 := by linear_combination 4*ht
  have h : 2*c=3*s := by
    have h' := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hW.ne' hL.ne')
    linarith
  refine ⟨(div_eq_iff hc.ne').2 (by linarith),?_,?_⟩
  have hh : 4*c^2=9*s^2 := by nlinarith [congrArg (fun x:ℝ => x^2) h]
  all_goals nlinarith
#print axioms source
end PhysicsPilot.Range0151_0200.N0173
