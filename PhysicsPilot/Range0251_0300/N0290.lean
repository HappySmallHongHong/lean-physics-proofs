import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/- Source: https://iopscience.iop.org/article/10.3847/1538-4357/aae0f9
Astrophysical Journal doi:10.3847/1538-4357/aae0f9 Eq9, Eggleton
approximate Roche-lobe radius fraction, x=q^(1/3)>0. Abstract astronomical
geometry; no orbit or real equipment guidance. -/
namespace PhysicsPilot.Range0251_0300.N0290
noncomputable def radius (x : ℝ) := (49/100)*x^2/((6/10)*x^2+Real.log (1+x))
theorem bounds (x : ℝ) (hx:0<x) :
    0<radius x ∧ radius x<49/60 := by
  have hl:0<Real.log (1+x):=Real.log_pos (by linarith)
  have hd:0<(6/10:ℝ)*x^2+Real.log (1+x):=by positivity
  unfold radius
  refine ⟨by positivity,(div_lt_iff₀ hd).2 ?_⟩
  nlinarith
theorem log_sensitivity (x : ℝ) (hx:0<x) :
    2*Real.log (1+x)-x/(1+x)>0 := by
  have h:0<1+x := by positivity
  have hi:0<(1+x)⁻¹:=inv_pos.mpr h
  have hne:(1+x)⁻¹≠1:=by intro he;have hc:=inv_eq_one.mp he;linarith
  have hl:=Real.log_lt_sub_one_of_pos hi hne
  rw [Real.log_inv] at hl
  have he:(1+x)⁻¹-1= -x/(1+x):=by field_simp [h.ne']
  rw [he] at hl
  have hp:0<Real.log (1+x):=Real.log_pos (by linarith)
  have hq : -Real.log (1+x)< -(x/(1+x)) := by simpa only [neg_div] using hl
  linarith
theorem derivative (x : ℝ) (hx:0<x) :
    HasDerivAt radius ((49/100)*x*(2*Real.log (1+x)-x/(1+x))/((6/10)*x^2+Real.log (1+x))^2) x := by
  have hl:0<Real.log (1+x):=Real.log_pos (by linarith)
  have hlog:0<1+x:=by positivity
  have hden:0<(6/10:ℝ)*x^2+Real.log (1+x):=by positivity
  have hn:=((hasDerivAt_id x).pow 2).const_mul (49/100)
  have h1:=((hasDerivAt_id x).pow 2).const_mul (6/10)
  have h2:=((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).log hlog.ne'
  unfold radius
  convert hn.div (h1.add h2) hden.ne' using 1
  simp
  field_simp [hlog.ne',hden.ne']
  ring
theorem slope_positive (x : ℝ) (hx:0<x) :
    0<(49/100:ℝ)*x*(2*Real.log (1+x)-x/(1+x))/((6/10)*x^2+Real.log (1+x))^2 := by
  have hl:0<Real.log (1+x):=Real.log_pos (by linarith)
  have hs:=log_sensitivity x hx
  positivity
#print axioms derivative
#print axioms slope_positive
#print axioms bounds
#print axioms log_sensitivity
end PhysicsPilot.Range0251_0300.N0290
