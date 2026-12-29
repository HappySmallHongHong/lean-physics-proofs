import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://ora.ox.ac.uk/objects/uuid%3A1deeb4d6-9f4c-480a-937c-33c4cbfd5418/files/m1efcde27c54051a65513c5658e010e37#page=2
Original logarithmic dielectric mixing rule, two positive components (standard unmodified model), Oxford dielectric polymer study Eqs1–3. Pure effective medium relation. -/
namespace PhysicsPilot.Range0301_0350.N0320
noncomputable def mix (a b f : ℝ) := Real.exp ((1-f)*Real.log a+f*Real.log b)
theorem endpoints (a b : ℝ) (ha:0<a) (hb:0<b) : mix a b 0=a ∧ mix a b 1=b := by
  simp [mix,Real.exp_log ha,Real.exp_log hb]
theorem monotone_in_fraction (a b x y : ℝ) (ha:0<a) (hab:a<b) (hxy:x<y) :
    mix a b x<mix a b y := by
  unfold mix
  apply Real.exp_lt_exp.mpr
  have hlog:=Real.log_lt_log ha hab
  nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hlog)]
theorem component_exchange (a b f : ℝ) : mix a b f=mix b a (1-f) := by unfold mix; congr 1; ring
#print axioms endpoints
#print axioms monotone_in_fraction
#print axioms component_exchange
end PhysicsPilot.Range0301_0350.N0320
