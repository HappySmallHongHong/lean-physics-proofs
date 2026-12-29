import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Wang et al. Sustainability (2021) 13(24) 13683,
doi:10.3390/su132413683, Eqs. (9), (13)–(15), tubular domestic
heat-pump thermal-storage model; fixed material properties,
natural convection ignored, all coefficients held fixed. -/
namespace PhysicsPilot.Range0001_0050.N0044

noncomputable def radius (ro rmax x : ℝ) : ℝ :=
  Real.sqrt (x*(rmax^2-ro^2)+ro^2)
noncomputable def resistance (ri ro r len h kw kp : ℝ) : ℝ :=
  1/(2*Real.pi*ri*len*h) +
    Real.log (ro/ri)/(2*Real.pi*kw*len) +
    Real.log (r/ro)/(2*Real.pi*kp*len)
noncomputable def liquidFraction (ro rmax r : ℝ) : ℝ :=
  (r^2-ro^2)/(rmax^2-ro^2)
noncomputable def effectiveness (res cap : ℝ) : ℝ :=
  1-Real.exp (-1/(res*cap))

theorem radius_from_fraction (ro rmax r x : ℝ)
    (hro : 0<ro) (hm : ro<rmax) (hr : 0≤r)
    (hx : liquidFraction ro rmax r=x) :
    radius ro rmax x = r := by
  have hdiff : 0<rmax^2-ro^2 := by nlinarith
  have hh : r^2-ro^2=x*(rmax^2-ro^2) := (div_eq_iff (ne_of_gt hdiff)).mp hx
  unfold radius
  rw [show x*(rmax^2-ro^2)+ro^2=r^2 by linarith, Real.sqrt_sq hr]

theorem radius_strict_mono (ro rmax x y : ℝ)
    (hro : 0<ro) (hm : ro<rmax) (hx : 0≤x) (hxy : x<y) :
    0<radius ro rmax x ∧ radius ro rmax x<radius ro rmax y := by
  have hd : 0<rmax^2-ro^2 := by nlinarith
  have hp : 0<x*(rmax^2-ro^2)+ro^2 := by positivity
  have hlt : x*(rmax^2-ro^2)+ro^2 < y*(rmax^2-ro^2)+ro^2 :=
    add_lt_add_right (mul_lt_mul_of_pos_right hxy hd) _
  unfold radius
  exact ⟨Real.sqrt_pos.2 hp, (Real.sqrt_lt_sqrt_iff hp.le).2 hlt⟩

theorem resistance_mono (ri ro rmax len h kw kp x y : ℝ)
    (hro : 0<ro) (hm : ro<rmax) (hlen : 0<len) (hkp : 0<kp)
    (hx : 0≤x) (hxy : x<y) :
    resistance ri ro (radius ro rmax x) len h kw kp <
    resistance ri ro (radius ro rmax y) len h kw kp := by
  obtain ⟨hp,hr⟩ := radius_strict_mono ro rmax x y hro hm hx hxy
  have hpos : 0<radius ro rmax x/ro := by positivity
  have hlt : radius ro rmax x/ro<radius ro rmax y/ro := (div_lt_div_iff_of_pos_right hro).2 hr
  have hl := Real.log_lt_log hpos hlt
  have hden : 0<2*Real.pi*kp*len := by positivity
  exact add_lt_add_left ((div_lt_div_iff_of_pos_right hden).2 hl) _

theorem effectiveness_decreases (r₁ r₂ cap : ℝ)
    (hr : 0<r₁) (hrr : r₁<r₂) (hc : 0<cap) :
    effectiveness r₂ cap < effectiveness r₁ cap := by
  have ha : 0<r₁*cap := by positivity
  have hab : r₁*cap<r₂*cap := mul_lt_mul_of_pos_right hrr hc
  have hf : 1/(r₂*cap) < 1/(r₁*cap) := div_lt_div_of_pos_left (by norm_num) ha hab
  have he : Real.exp (-1/(r₁*cap)) < Real.exp (-1/(r₂*cap)) := by
    apply Real.exp_lt_exp.mpr
    rw [neg_div, neg_div]
    exact neg_lt_neg hf
  unfold effectiveness
  linarith

theorem effectiveness_liquid_fraction_decreases
    (ri ro rmax len h kw kp x y cap : ℝ)
    (hro : 0<ro) (hm : ro<rmax) (hlen : 0<len) (hkp : 0<kp)
    (hx : 0≤x) (hxy : x<y) (hc : 0<cap)
    (hr : 0<resistance ri ro (radius ro rmax x) len h kw kp) :
    effectiveness (resistance ri ro (radius ro rmax y) len h kw kp) cap <
      effectiveness (resistance ri ro (radius ro rmax x) len h kw kp) cap :=
  effectiveness_decreases _ _ cap hr
    (resistance_mono ri ro rmax len h kw kp x y hro hm hlen hkp hx hxy) hc

#print axioms radius_from_fraction
#print axioms radius_strict_mono
#print axioms resistance_mono
#print axioms effectiveness_decreases
#print axioms effectiveness_liquid_fraction_decreases
end PhysicsPilot.Range0001_0050.N0044
