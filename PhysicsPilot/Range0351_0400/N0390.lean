import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

-- Primary source: https://repository.si.edu/server/api/core/bitstreams/515e6421-342c-4df2-86e8-770f3fb80b45/content#page=3
namespace PhysicsPilot.Range0351_0400.N0390
noncomputable section

def F (a b x : ℝ) := (1-Real.exp (-a*x))*Real.exp (-b*x)
theorem origin (a b : ℝ) : F a b 0=0 := by simp [F]
theorem positive (a b x : ℝ) (ha : 0<a) (hx : 0<x) : 0<F a b x := by
  unfold F
  have h : Real.exp (-a*x)<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact mul_pos (sub_pos.mpr h) (Real.exp_pos _)
theorem derivative (a b x : ℝ) :
    HasDerivAt (F a b) (Real.exp (-(a+b)*x)*((a+b)-b*Real.exp (a*x))) x := by
  have h1 := ((hasDerivAt_id x).const_mul (-a)).exp
  have h2 := ((hasDerivAt_id x).const_mul (-b)).exp
  have h3 := ((hasDerivAt_const x (1:ℝ)).sub h1).mul h2
  convert h3 using 1
  rw [show -(a+b)*x=-a*x+-b*x by ring,Real.exp_add]
  have he : Real.exp (-a*x)*Real.exp (a*x)=1 := by
    rw [← Real.exp_add,show -a*x+a*x=0 by ring,Real.exp_zero]
  simp only [id_eq,mul_one]
  linear_combination -b*Real.exp (-b*x)*he
theorem critical_threshold (a b x : ℝ) (ha : 0<a) (hb : 0<b) :
    0 < deriv (F a b) x ↔ x < Real.log ((a+b)/b)/a := by
  rw [(derivative a b x).deriv, mul_pos_iff_of_pos_left (Real.exp_pos _)]
  rw [lt_div_iff₀ ha]
  have hh : 0<(a+b)/b := by positivity
  have he := Real.exp_log hh
  constructor
  · intro h
    apply Real.exp_lt_exp.mp
    rw [he]
    apply (lt_div_iff₀ hb).mpr
    linarith [show b*Real.exp (x*a)=Real.exp (a*x)*b by ring]
  · intro h
    have hh2 := Real.exp_lt_exp.mpr h
    rw [he,lt_div_iff₀ hb] at hh2
    rw [show x*a=a*x by ring] at hh2
    linarith

theorem peak_positive (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    0<Real.log ((a+b)/b)/a := by
  apply div_pos _ ha
  apply Real.log_pos
  apply (lt_div_iff₀ hb).mpr
  linarith
theorem unique_peak (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    ∀ x ≠ Real.log ((a+b)/b)/a, F a b x < F a b (Real.log ((a+b)/b)/a) := by
  let c := Real.log ((a+b)/b)/a
  have hcont : Continuous (F a b) := continuous_iff_continuousAt.mpr (fun x => (derivative a b x).continuousAt)
  have hincr : StrictMonoOn (F a b) (Set.Iic c) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _) hcont.continuousOn
    intro x hx
    rw [interior_Iic] at hx
    exact (critical_threshold a b x ha hb).mpr hx
  have hdecr : StrictAntiOn (F a b) (Set.Ici c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) hcont.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have hxc : c<x := hx
    have hx1 : Real.log ((a+b)/b)<x*a := (div_lt_iff₀ ha).mp hxc
    have hpos : 0<(a+b)/b := by positivity
    have hx2 := Real.exp_lt_exp.mpr hx1
    rw [Real.exp_log hpos,div_lt_iff₀ hb,show x*a=a*x by ring] at hx2
    rw [(derivative a b x).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  intro x hx
  rcases lt_or_gt_of_ne hx with h|h
  · exact hincr h.le (show c ∈ Set.Iic c from Set.mem_Iic.mpr le_rfl) h
  · exact hdecr (show c ∈ Set.Ici c from Set.mem_Ici.mpr le_rfl) h.le h

end
#print axioms origin
#print axioms positive
#print axioms derivative
#print axioms critical_threshold
#print axioms peak_positive
#print axioms unique_peak
end PhysicsPilot.Range0351_0400.N0390
