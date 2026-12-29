import Mathlib.Tactic
/- Source: https://www.mdpi.com/2073-4441/13/16/2179
Water 13(16)2179 Eq9, scalar positive-velocity slice of Darcy–Forchheimer momentum-loss magnitude. Exact abstract two-point algebra, not a filter design or operational setting. -/
namespace PhysicsPilot.Range0251_0300.N0255
def loss (a b v : ℝ) := a*v+b*v^2
theorem normalized (a b v : ℝ) (hv:0<v) : loss a b v/v=a+b*v := by
  unfold loss
  field_simp [hv.ne']; ring
theorem two_point_identification (a b v w P Q : ℝ) (hv:0<v) (hvw:v<w)
    (hP:P=loss a b v) (hQ:Q=loss a b w) :
    b=(Q/w-P/v)/(w-v) ∧ a=P/v-b*v := by
  have hw : 0<w := lt_trans hv hvw
  rw [hP,hQ,normalized a b v hv,normalized a b w hw]
  constructor
  · apply (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hvw))).2
    ring
  · ring
theorem detect_quadratic (a b v w : ℝ) (hv:0<v) (hvw:v<w) :
    loss a b v/v < loss a b w/w ↔ 0<b := by
  rw [normalized a b v hv,normalized a b w (lt_trans hv hvw)]
  constructor
  · intro h
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hvw.le)
    nlinarith
  · intro hb
    exact add_lt_add_left (mul_lt_mul_of_pos_left hvw hb) _
#print axioms normalized
#print axioms two_point_identification
#print axioms detect_quadratic
end PhysicsPilot.Range0251_0300.N0255
