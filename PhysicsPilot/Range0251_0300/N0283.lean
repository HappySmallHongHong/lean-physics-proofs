import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/- Source: https://iris-optics.com/learn/image-quality/ctf-mtf/
Gaussian optical image-quality response MTF(f)=exp(−2π²σ² f²), source Iris Optics Contrast Transfer and Spatial Resolution, Gaussian blur only section https://iris-optics.com/learn/image-quality/ctf-mtf/ ; independent original cascade analysis LumoLabs Understanding Image Sharpness §1.4 https://www.falklumo.com/lumolabs/articles/sharpness/index.html . Classroom photography blur only. -/
namespace PhysicsPilot.Range0251_0300.N0283
noncomputable def mtf (s f : ℝ) := Real.exp (-2*Real.pi^2*s^2*f^2)
theorem cascade (s t f : ℝ) : mtf s f*mtf t f=mtf (Real.sqrt (s^2+t^2)) f := by
  unfold mtf
  rw [← Real.exp_add,Real.sq_sqrt (by positivity : 0≤s^2+t^2)]
  congr 1
  ring
theorem half_cutoff (s f : ℝ) (hs:0<s) (hf:0≤f) :
    mtf s f=1/2 ↔ f=Real.sqrt (Real.log 2/(2*Real.pi^2*s^2)) := by
  have hden:0<2*Real.pi^2*s^2 := by positivity
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hratio:0<Real.log 2/(2*Real.pi^2*s^2):=div_pos hlog hden
  constructor
  · intro h
    unfold mtf at h
    have hl:=congrArg Real.log h
    rw [Real.log_exp,Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_one] at hl
    have he:f^2=Real.log 2/(2*Real.pi^2*s^2) := (eq_div_iff hden.ne').2 (by nlinarith)
    rw [← he,Real.sqrt_sq hf]
  · intro h
    unfold mtf
    rw [h,Real.sq_sqrt hratio.le]
    rw [show -2*Real.pi^2*s^2*(Real.log 2/(2*Real.pi^2*s^2)) = -Real.log 2 by field_simp [hden.ne']; ring]
    rw [Real.exp_neg,Real.exp_log (by norm_num : 0<(2:ℝ))]
    norm_num
#print axioms cascade
#print axioms half_cutoff
end PhysicsPilot.Range0251_0300.N0283
