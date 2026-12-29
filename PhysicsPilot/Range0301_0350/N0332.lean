import Mathlib

/- Source: https://www.itu.int/dms_pubrec/itu-r/rec/bt/R-REC-BT.2100-2-201807-S%21%21PDF-E.pdf#page=7
PQ inverse EOTF normalized luminance core, Table 4. Positive power exponent and exact rational constants. -/
namespace PhysicsPilot.Range0301_0350.N0332
noncomputable section

def c1 : ℝ := 3424/4096
def c2 : ℝ := (2413/4096)*32
def c3 : ℝ := (2392/4096)*32
def m1 : ℝ := 2610/16384
def m2 : ℝ := (2523/4096)*128
def core (p : ℝ) := (c1+c2*p)/(1+c3*p)
theorem core_pos (p : ℝ) (hp : 0≤p) : 0<core p := by
  unfold core c1 c2 c3
  positivity
theorem strictly_increasing (p q : ℝ) (hp : 0≤p) (hpq : p<q) : core p<core q := by
  have hq : 0≤q := le_trans hp (le_of_lt hpq)
  unfold core c1 c2 c3
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith
theorem core_endpoints : core 0 = c1 ∧ core 1=1 := by norm_num [core,c1,c2,c3]
def encode (y : ℝ) := (core (y^m1))^m2
theorem encode_strict (x y : ℝ) (hx : 0≤x) (hxy : x<y) : encode x<encode y := by
  have hp : x^m1 < y^m1 := Real.rpow_lt_rpow hx hxy (by norm_num [m1])
  have hpx : 0≤x^m1 := Real.rpow_nonneg hx _
  unfold encode
  apply Real.rpow_lt_rpow (le_of_lt (core_pos _ hpx)) (strictly_increasing _ _ hpx hp)
  norm_num [m2]

end
#print axioms core_pos
#print axioms strictly_increasing
#print axioms core_endpoints
#print axioms encode_strict
end PhysicsPilot.Range0301_0350.N0332
