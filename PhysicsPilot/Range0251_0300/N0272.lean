import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Source: https://www.mdpi.com/2075-4434/14/1/4
Galaxies 14(1)4 Eq3, circularized/elliptical radial coordinate normalized by positive effective radius; exponent p=1/n>0 and b>0. Conditional astronomical brightness profile. -/
namespace PhysicsPilot.Range0251_0300.N0272
noncomputable def intensity (I b p x : ℝ) := I*Real.exp (-b*(x^p-1))
theorem normalized_value (I b p : ℝ) : intensity I b p 1=I := by simp [intensity]
theorem log_slope (I b p x : ℝ) (hI:0<I) (hx:0<x) :
    HasDerivAt (fun y => Real.log (intensity I b p y)) (-b*p*x^(p-1)) x := by
  have hh := (hasDerivAt_id x).rpow_const (Or.inl hx.ne') (p:=p)
  have hh2 := (hh.sub_const 1).const_mul (-b)
  have hh3 := (hasDerivAt_const x (Real.log I)).add hh2
  have eql : (fun y => Real.log (intensity I b p y)) = (fun y => Real.log I+(-b)*(y^p-1)) := by
    funext y
    unfold intensity
    rw [Real.log_mul hI.ne' (Real.exp_ne_zero _),Real.log_exp]
  rw [eql]
  convert hh3 using 1
  simp only [id_eq,one_mul,zero_add]
  ring
theorem declining (I b p x y : ℝ) (hI:0<I) (hb:0<b) (hp:0<p) (hx:0≤x) (hxy:x<y) :
    intensity I b p y < intensity I b p x := by
  have h := Real.rpow_lt_rpow hx hxy hp
  unfold intensity
  apply mul_lt_mul_of_pos_left _ hI
  apply Real.exp_lt_exp.mpr
  nlinarith [mul_pos hb (sub_pos.mpr h)]
#print axioms normalized_value
#print axioms log_slope
#print axioms declining
end PhysicsPilot.Range0251_0300.N0272
