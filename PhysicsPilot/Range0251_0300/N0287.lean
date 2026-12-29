import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2011.pdf#page=11
AAPT PhysicsBowl 2011 Q50 p11: rest-frame stick angle 30°, moving frame
60°. Equal transverse length; longitudinal length contraction at simultaneous
coordinate time. Tangent ratio 3 is expressed using squared speed fraction. -/
namespace PhysicsPilot.Range0251_0300.N0287
theorem angle_contraction (x y xp : ℝ) (_hx:0<x) (_hxp:0<xp)
    (hrest:y*Real.sqrt 3=x) (hmoved:y=Real.sqrt 3*xp) : x=3*xp := by
  rw [hmoved] at hrest
  calc x = (Real.sqrt 3*xp)*Real.sqrt 3 := hrest.symm
       _ = (Real.sqrt 3)^2*xp := by ring
       _ = 3*xp := by rw [Real.sq_sqrt (by norm_num)]
theorem source_speed (x xp beta : ℝ) (_hx:0<x) (hxp:0<xp) (hb:0≤beta)
    (ht:x=3*xp) (hcontract:xp^2=x^2*(1-beta^2)) :
    beta=2*Real.sqrt 2/3 := by
  have hsq : beta^2=8/9 := by
    rw [ht] at hcontract
    have h : xp^2*(9*beta^2-8)=0 := by nlinarith [hcontract]
    rcases mul_eq_zero.mp h with h1|h2
    · nlinarith
    · linarith
  have hnon:0≤2*Real.sqrt 2/3 := by positivity
  have h2:(2*Real.sqrt 2/3)^2=8/9 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]
    norm_num
  have h3 : beta^2=(2*Real.sqrt 2/3)^2 := hsq.trans h2.symm
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h3).elim id (fun hn => by linarith)
#print axioms angle_contraction
#print axioms source_speed
end PhysicsPilot.Range0251_0300.N0287
