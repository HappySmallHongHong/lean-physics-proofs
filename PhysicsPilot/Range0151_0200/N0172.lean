import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! AAPT 2017 Q40 p9: equal masses M, frictionless fixed incline, sin=s, cos=c; acceleration vertically -g s² derived from a=-g s along upslope and vertical projection. Table normal force M g (2−s²). -/
namespace PhysicsPilot.Range0151_0200.N0172
theorem normal (m g s c N a : ℝ) (hm : 0<m) (hg : 0<g)
    (_hs : 0≤s) (_hc : 0≤c) (hunit : s^2+c^2=1)
    (hacc : a= -g*s^2) (hnet : N-2*m*g=m*a) :
    N=m*g*(2-s^2) ∧ m*g≤N ∧ N≤2*m*g := by
  have h : N=m*g*(2-s^2) := by rw [hacc] at hnet; nlinarith
  have h1 : 0≤m*g*c^2 := by positivity
  have h2 : 0≤m*g*s^2 := by positivity
  have he : m*g*s^2+m*g*c^2=m*g := by
    calc _=m*g*(s^2+c^2) := by ring
         _=_ := by rw [hunit]; ring
  exact ⟨h,by nlinarith,by nlinarith⟩
#print axioms normal
end PhysicsPilot.Range0151_0200.N0172
