import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://emtoolbox.nist.gov/wavelength/EquationA22.asp
NIST Engineering Metrology Toolbox Eq A22. Standard dry-air normalized refractivity dispersion as function of squared vacuum wavenumber s. No instrument calibration claim. -/
namespace PhysicsPilot.Range0301_0350.N0316
noncomputable def refractivity (s : ℝ) := 5792105/(238.0185-s)+167917/(57.362-s)
theorem positive (s : ℝ) (hs:s<57.362) : 0<refractivity s := by
  unfold refractivity
  have hp:0<(238.0185:ℝ)-s:=by linarith
  have hq:0<(57.362:ℝ)-s:=by linarith
  positivity
theorem increasing_wavenumber (x y : ℝ) (hxy:x<y) (hy:y<57.362) :
    refractivity x<refractivity y := by
  unfold refractivity
  have h1:(5792105:ℝ)/(238.0185-x)<5792105/(238.0185-y):=by
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
    linarith
  have h2:(167917:ℝ)/(57.362-x)<167917/(57.362-y):=by
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
    linarith
  linarith
#print axioms positive
#print axioms increasing_wavenumber
end PhysicsPilot.Range0301_0350.N0316
