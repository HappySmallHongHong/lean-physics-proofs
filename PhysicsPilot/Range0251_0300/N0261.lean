import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/- Source: https://www.cambridge.org/core/journals/publications-of-the-astronomical-society-of-australia/article/profiler-a-fast-and-versatile-new-program-for-decomposing-galaxy-light-profiles/D5482C58FA70554C6B5C7B8D69749EDB
Profiler, PASA 33 e022 (2016) Eq3 Moffat radial PSF; normalized profile in Geneva Reduction and Analysis Pipeline MNRAS 455(2)2178 p3 (https://academic.oup.com/mnras/article-pdf/455/2/2178/18512416/stv2398.pdf#page=3). For β>1 the encircled flux fraction has derivative equal to 2πr times normalized profile. No particular optical instrument design. -/
namespace PhysicsPilot.Range0251_0300.N0261
noncomputable def fraction (a b r : ℝ) := 1-(1+(r/a)^2)^(1-b)
noncomputable def profile (a b r : ℝ) := (b-1)/(Real.pi*a^2)*(1+(r/a)^2)^(-b)
theorem radial_integrand (a b r : ℝ) (ha:0<a) :
    HasDerivAt (fraction a b) (2*Real.pi*r*profile a b r) r := by
  have hbase : 0<1+(r/a)^2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x/a) (1/a) r := by
    simpa using (hasDerivAt_id r).div_const a
  have h2 : HasDerivAt (fun x : ℝ => 1+(x/a)^2) (2*(r/a)*(1/a)) r := by
    convert (hasDerivAt_const r (1:ℝ)).add (h1.pow 2) using 1; ring
  have h3 := h2.rpow_const (Or.inl hbase.ne') (p:=1-b)
  have h4 := (hasDerivAt_const r (1:ℝ)).sub h3
  convert h4 using 1
  unfold profile
  rw [show (1-b)-1 = -b by ring]
  field_simp [ha.ne',Real.pi_ne_zero]
  ring
theorem starts_zero (a b : ℝ) : fraction a b 0=0 := by
  simp [fraction]
theorem strict_growth (a b : ℝ) (ha:0<a) (hb:1<b) :
    StrictMonoOn (fraction a b) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx; exact (radial_integrand a b x ha).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(radial_integrand a b x ha).deriv]
    unfold profile
    have hbx : 0<b-1 := sub_pos.mpr hb
    have hx0 : 0<x := hx
    positivity
theorem encircled_integral (a b r : ℝ) (ha:0<a) (_hr:0≤r) :
    (∫ x in (0:ℝ)..r, 2*Real.pi*x*profile a b x) = fraction a b r := by
  have hc : Continuous (fun x : ℝ => 2*Real.pi*x*profile a b x) := by
    unfold profile
    have hb : Continuous (fun x : ℝ => 1+(x/a)^2) := by fun_prop
    have hp : Continuous (fun x : ℝ => (1+(x/a)^2)^(-b)) :=
      hb.rpow_const (fun x => Or.inl (by positivity : 1+(x/a)^2≠0))
    exact ((continuous_const.mul continuous_id).mul (continuous_const.mul hp))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fraction a b) (f':=fun x => 2*Real.pi*x*profile a b x)
      (a:=0) (b:=r) (fun x _ => radial_integrand a b x ha) (hc.intervalIntegrable 0 r),
    starts_zero,sub_zero]
#print axioms radial_integrand
#print axioms starts_zero
#print axioms strict_growth
#print axioms encircled_integral
end PhysicsPilot.Range0251_0300.N0261
