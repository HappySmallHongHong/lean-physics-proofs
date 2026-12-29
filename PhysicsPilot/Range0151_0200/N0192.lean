import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
/-! 2016 Q39–40 p9. Initial velocity left 17m/s, after CCW 55° tangential
velocity left/down; average acceleration vertical down 9.8m/s² (given, not g).
Exact symbolic result conditional on cosine/sine of the stated angle. -/
namespace PhysicsPilot.Range0151_0200.N0192
theorem endpoints (c s V T : ℝ) (hc : 0<c) (hs : 0<s)
    (hx : V*c=17) (hy : V*s=(49/5)*T) :
    V=17/c ∧ T=85*s/(49*c) ∧ 0<V ∧ 0<T := by
  have hV : V=17/c := (eq_div_iff (ne_of_gt hc)).2 hx
  have hT : T=85*s/(49*c) := by
    apply (eq_div_iff (by positivity : 49*c≠0)).2
    nlinarith [congrArg (fun x : ℝ => x*s) hx,congrArg (fun x : ℝ => x*c) hy]
  exact ⟨hV,hT,by rw [hV]; positivity,by rw [hT]; positivity⟩
theorem enclosure (c s V T : ℝ) (hc1 : 573/1000<c) (hc2 : c<575/1000)
    (hs1 : 818/1000<s) (hs2 : s<820/1000)
    (hx : V*c=17) (hy : V*s=(49/5)*T) :
    (295/10:ℝ)<V ∧ V<297/10 ∧ (246/100:ℝ)<T ∧ T<249/100 := by
  have hc : 0<c := by linarith
  have hs : 0<s := by linarith
  obtain ⟨hV,hT,_,_⟩ := endpoints c s V T hc hs hx hy
  rw [hV,hT]
  refine ⟨?_,?_,?_,?_⟩
  · apply (lt_div_iff₀ hc).2; linarith
  · apply (div_lt_iff₀ hc).2; linarith
  · apply (lt_div_iff₀ (by positivity : 0<49*c)).2; linarith
  · apply (div_lt_iff₀ (by positivity : 0<49*c)).2; linarith
theorem source_angle (V T : ℝ)
    (hx : V*Real.cos (11*Real.pi/36)=17)
    (hy : V*Real.sin (11*Real.pi/36)=(49/5)*T) :
    V=17/Real.cos (11*Real.pi/36) ∧
    T=85*Real.sin (11*Real.pi/36)/(49*Real.cos (11*Real.pi/36)) := by
  have hc : 0<Real.cos (11*Real.pi/36) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hs : 0<Real.sin (11*Real.pi/36) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  exact ⟨(endpoints _ _ _ _ hc hs hx hy).1,(endpoints _ _ _ _ hc hs hx hy).2.1⟩
#print axioms source_angle
#print axioms endpoints
#print axioms enclosure
end PhysicsPilot.Range0151_0200.N0192
