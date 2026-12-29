import Mathlib.Tactic
/-! AAPT PhysicsBowl 2025 Q8 p.3. Uniform stream speed c>0 less than swimmer's
fixed relative-water speed v. Axial swimmer components x,y (m/s), x²+y²=v²;
ground velocity (x+c,y). Exact extrema and endpoints, plus crossing time
for positive transverse component across width W. Ideal steady flow.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=3 -/
namespace PhysicsPilot.Range0001_0050.N0032
theorem bounds (v c x y : ℝ) (_hv : 0<v) (hc : 0<c) (_hc' : c<v)
    (h : x^2+y^2=v^2) :
    (v-c)^2 ≤ (x+c)^2+y^2 ∧ (x+c)^2+y^2 ≤ (v+c)^2 := by
  have hb : -v≤x ∧ x≤v := by
    constructor <;> by_contra! hx
    · nlinarith [mul_pos (sub_pos.mpr hx) (show 0<v-x by linarith),sq_nonneg y]
    · nlinarith [mul_pos (sub_pos.mpr hx) (show 0<x+v by linarith),sq_nonneg y]
  constructor <;> nlinarith [mul_nonneg hc.le (show 0≤x+v by linarith [hb.1]),mul_nonneg hc.le (sub_nonneg.mpr hb.2)]
theorem unequal (v c : ℝ) (hv : 0<v) (hc : 0<c) :
    (v+c)^2>(-v+c)^2 := by nlinarith [mul_pos hv hc]
theorem crossing (v x y W : ℝ) (hv : 0<v) (hy : 0<y) (hW : 0<W)
    (h : x^2+y^2=v^2) : W/v≤W/y := by
  have hb : y≤v := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0<y+v by positivity),sq_nonneg x]
  exact div_le_div_of_nonneg_left hW.le hy hb
theorem endpoints (v c W : ℝ) (hv : 0<v) :
    (v^2+(0:ℝ)^2=v^2 ∧ (v+c)^2+0^2=(v+c)^2) ∧
    ((-v)^2+(0:ℝ)^2=v^2 ∧ (-v+c)^2+0^2=(v-c)^2) ∧
    ((0:ℝ)^2+v^2=v^2 ∧ 0<v ∧ W/v=W/v) := by
  refine ⟨⟨by ring,by ring⟩,⟨by ring,by ring⟩,⟨by ring,hv,rfl⟩⟩
#print axioms endpoints
#print axioms bounds
#print axioms unequal
#print axioms crossing
end PhysicsPilot.Range0001_0050.N0032
