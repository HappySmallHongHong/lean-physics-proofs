import Mathlib.Tactic
/-! Materials 12 (2019) 3562 Eq.(3): AlN-filled silicone-rubber thermal model.
https://www.mdpi.com/1996-1944/12/21/3562
1−φ=(kp−kc)/(kp−km)*(km/kc)^(1/3). For kp>km>0 and km≤kc≤kp,
deduce exact cubic residual and strict decrease of inferred unfilled fraction.
Paper reports low-temperature experimental mismatch; only a model implication. -/
namespace PhysicsBatch07.BruggemanAlNThermal
noncomputable def unfilled (kp km kc : ℝ) : ℝ := (kp-kc)/(kp-km)*(km/kc)^(1/3:ℝ)
theorem endpoints (kp km : ℝ) (hm:0<km) (hp:km<kp) :
    unfilled kp km km=1 ∧ unfilled kp km kp=0 := by
  unfold unfilled
  have h : kp-km≠0 := ne_of_gt (sub_pos.mpr hp)
  simp [h,ne_of_gt hm]
theorem decreasing (kp km c d : ℝ) (hm:0<km) (hc:km≤c) (hcd:c<d) (hd:d≤kp) :
    unfilled kp km d<unfilled kp km c := by
  have hc0:0<c:=lt_of_lt_of_le hm hc
  have hd0:0<d:=lt_trans hc0 hcd
  have hkm:0<kp-km := by linarith
  have hd1:0≤(kp-d)/(kp-km) := div_nonneg (sub_nonneg.mpr hd) (le_of_lt hkm)
  have hcd1:(kp-d)/(kp-km)<(kp-c)/(kp-km) := by
    apply (div_lt_div_iff_of_pos_right hkm).2
    linarith
  have hpow0:0<(km/c)^(1/3:ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hpows:(km/d)^(1/3:ℝ)≤(km/c)^(1/3:ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    apply div_le_div_of_nonneg_left (le_of_lt hm) hc0 (le_of_lt hcd)
  unfold unfilled
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpows hd1) (mul_lt_mul_of_pos_right hcd1 hpow0)
theorem cubic (kp km c : ℝ) (hm:0<km) (hc:0<c) (hd:kp-km≠0) :
    (unfilled kp km c)^3*c*(kp-km)^3=(kp-c)^3*km := by
  have hpow : ((km/c)^(1/3:ℝ))^3=km/c := by
    rw [← Real.rpow_mul_natCast (by positivity : 0≤km/c)]
    norm_num
  unfold unfilled
  rw [mul_pow,hpow]
  field_simp; ring
#print axioms cubic
#print axioms endpoints
#print axioms decreasing
end PhysicsBatch07.BruggemanAlNThermal
