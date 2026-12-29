import Mathlib

/- Source: https://www.mdpi.com/2073-4360/12/6/1230
Fixed-temperature empirical normalized Tait volume, with positive V0,B,C; no operating pressure claim. -/
namespace PhysicsPilot.Range0301_0350.N0338
noncomputable section

def volume (v b c p : ℝ) := v*(1-c*Real.log (1+p/b))
theorem decreasing (v b c p q : ℝ) (hv : 0<v) (hb : 0<b) (hc : 0<c) (hp : 0≤p) (hpq : p<q) :
  volume v b c q<volume v b c p := by
  have h := Real.log_lt_log (show 0<1+p/b by positivity)
    (show 1+p/b<1+q/b by gcongr)
  unfold volume
  apply mul_lt_mul_of_pos_left _ hv
  nlinarith
theorem positive_iff (v b c p : ℝ) (hv : 0<v) (hc : 0<c) :
  0<volume v b c p ↔ Real.log (1+p/b)<1/c := by
  unfold volume
  rw [mul_pos_iff_of_pos_left hv,lt_div_iff₀ hc]
  constructor <;> intro h <;> nlinarith
theorem zero_pressure (v b c : ℝ) : volume v b c 0=v := by simp [volume]

end
#print axioms decreasing
#print axioms positive_iff
#print axioms zero_pressure
end PhysicsPilot.Range0301_0350.N0338
