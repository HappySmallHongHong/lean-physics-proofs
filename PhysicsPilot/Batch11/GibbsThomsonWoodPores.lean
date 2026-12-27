import Mathlib.Tactic
/-! Forests12(7)886 Eq5,6. Approx D=k/ΔT, k≈39.6 K nm, plus stated 0.6 nm
diameter correction. Positive depressions and common k. Two-point corrected
ratio, not exact experimental calibration or pore distribution. -/
namespace PhysicsBatch11.GibbsThomsonWoodPores
noncomputable def effective (k dt : ℝ) := k/dt
noncomputable def corrected (k dt : ℝ) := effective k dt+0.6
theorem corrected_ratio (k u v : ℝ) (hk : 0<k) (hu : 0<u) (huv : u<v) :
    0.6<corrected k v ∧ corrected k v<corrected k u ∧
    (corrected k u-0.6)/(corrected k v-0.6)=v/u ∧
    corrected k u-corrected k v=k*(v-u)/(u*v) := by
  have hv : 0<v := lt_trans hu huv
  have hp : 0<effective k v := by unfold effective; positivity
  have hlt : effective k v<effective k u := div_lt_div_of_pos_left hk hu huv
  refine ⟨by unfold corrected;linarith,by unfold corrected;linarith,?_,?_⟩
  · unfold corrected effective; ring_nf; field_simp [hu.ne',hv.ne',hk.ne'];ring
  · unfold corrected effective; field_simp [hu.ne',hv.ne'];ring
#print axioms corrected_ratio
end PhysicsBatch11.GibbsThomsonWoodPores
