import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/- Source: https://pmc.ncbi.nlm.nih.gov/articles/PMC4227665/
Moore 2014 Development and Current Status of the Cambridge Loudness
Models Eqs1,2, Glasberg–Moore rounded ERB_N model for frequency in Hz.
Mathematical model of auditory frequency scale, no medical guidance. -/
namespace PhysicsPilot.Range0251_0300.N0296
noncomputable def bandwidth (f : ℝ) := (247/10)*(1+(437/100000)*f)
noncomputable def rate (f : ℝ) := (214/10)*Real.log (1+(437/100000)*f)/Real.log 10
theorem derivative (f : ℝ) (hf:0≤f) :
    HasDerivAt rate ((214/10)*(437/100000)/((1+(437/100000)*f)*Real.log 10)) f := by
  have h : 0<1+(437/100000:ℝ)*f := by positivity
  have hd := (hasDerivAt_const f (1:ℝ)).add ((hasDerivAt_id f).const_mul (437/100000))
  have hlog := ((hd.log h.ne').const_mul (214/10)).div_const (Real.log 10)
  convert hlog using 1
  simp
  field_simp [h.ne',(Real.log_pos (by norm_num : (1:ℝ)<10)).ne']
  ring
theorem bandwidth_rate_product (f : ℝ) (hf:0≤f) :
    bandwidth f * ((214/10)*(437/100000)/((1+(437/100000)*f)*Real.log 10))
      = (247/10)*(214/10)*(437/100000)/Real.log 10 := by
  have h : 0<1+(437/100000:ℝ)*f := by positivity
  have hl:Real.log 10≠0:=(Real.log_pos (by norm_num)).ne'
  unfold bandwidth
  field_simp [h.ne',hl]
  ring
#print axioms derivative
#print axioms bandwidth_rate_product
end PhysicsPilot.Range0251_0300.N0296
