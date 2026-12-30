import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://nepis.epa.gov/Exe/ZyPURL.cgi?Dockey=P100NYRA.TXT
namespace PhysicsPilot.Range0351_0400.N0396
noncomputable section

-- Potential capacity only; not actual rainfall-limited infiltration.
def f (f0 fi k t : ℝ) := fi+(f0-fi)*Real.exp (-k*t)
def F (f0 fi k t : ℝ) := fi*t+(f0-fi)*(1-Real.exp (-k*t))/k
theorem primitive (f0 fi k t : ℝ) (hk : 0<k) :
    HasDerivAt (F f0 fi k) (f f0 fi k t) t := by
  have h1 := ((hasDerivAt_id t).const_mul (-k)).exp
  have h2 := ((hasDerivAt_const t (1:ℝ)).sub h1).const_mul (f0-fi)
  have h3 := ((hasDerivAt_id t).const_mul fi).add (h2.div_const k)
  convert h3 using 1
  simp only [id_eq,mul_one]
  unfold f
  field_simp [ne_of_gt hk]
  ring
theorem origin (f0 fi k : ℝ) : F f0 fi k 0=0 ∧ f f0 fi k 0=f0 := by
  simp [F,f]
theorem decreasing (f0 fi k x y : ℝ) (h : fi<f0) (hk : 0<k) (hxy : x<y) :
    f f0 fi k y<f f0 fi k x := by
  unfold f
  exact add_lt_add_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [mul_pos hk (sub_pos.mpr hxy)])) (sub_pos.mpr h)) _
theorem bounded_capacity (f0 fi k t : ℝ) (h : fi<f0) (hk : 0<k) (ht : 0≤t) :
    fi<f f0 fi k t ∧ f f0 fi k t≤f0 := by
  unfold f
  have he : Real.exp (-k*t)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp := mul_pos (sub_pos.mpr h) (Real.exp_pos (-k*t))
  have hb := mul_le_mul_of_nonneg_left he (sub_pos.mpr h).le
  constructor <;> linarith

end
#print axioms primitive
#print axioms origin
#print axioms decreasing
#print axioms bounded_capacity
end PhysicsPilot.Range0351_0400.N0396
