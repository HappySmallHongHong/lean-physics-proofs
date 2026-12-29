import Mathlib.Tactic
/- Source: https://wiki.jmonkeyengine.org/docs/3.4/tutorials/_attachments/Schlick94.pdf
Schlick 1994 An Inexpensive BRDF Model for Physically-based Rendering,
Eq15, normalized Fresnel approximation for artistic rendering, cosine c in
[0,1] and reflectance R in [0,1]. Not exact Fresnel law. -/
namespace PhysicsPilot.Range0251_0300.N0293
def reflectance (R c : ℝ) := R+(1-R)*(1-c)^5
theorem endpoints (R : ℝ) : reflectance R 0=1 ∧ reflectance R 1=R := by
  norm_num [reflectance]
theorem bounds (R c : ℝ) (_hR:0≤R) (hR1:R≤1) (hc:0≤c) (hc1:c≤1) :
    R≤reflectance R c ∧ reflectance R c≤1 := by
  have h0:0≤1-c:=by linarith
  have h1:1-c≤1:=by linarith
  have hp:0≤(1-c)^5:=by positivity
  have hp1:(1-c)^5≤1:=by simpa using pow_le_pow_left₀ h0 h1 5
  have hm:0≤1-R:=by linarith
  unfold reflectance
  constructor <;> nlinarith [mul_nonneg hm hp,mul_nonneg hm (sub_nonneg.mpr hp1)]
theorem decreases (R c d : ℝ) (hR:R<1) (_hc:0≤c) (hcd:c<d) (hd:d≤1) :
    reflectance R d<reflectance R c := by
  have h:=pow_lt_pow_left₀ (sub_lt_sub_left hcd 1) (by linarith : 0≤1-d) (by norm_num : 5≠0)
  unfold reflectance
  exact add_lt_add_left (mul_lt_mul_of_pos_left h (by linarith)) R
#print axioms endpoints
#print axioms bounds
#print axioms decreases
end PhysicsPilot.Range0251_0300.N0293
