import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0132
-- AAPT 2019 Q32 p7, floating blocks, same total weights and liquid density,
-- ideal hydrostatic balance and constant horizontal basin area.
theorem displaced_equal (r g a w1 w2 v1 v2 v h1 h2 : ℝ)
    (hr : 0<r) (hg : 0<g) (ha : 0<a)
    (h1b : r*g*v1=w1) (h2b : r*g*v2=w2) (hb : r*g*v=w1+w2)
    (hs : a*h1=v1+v2) (ht : a*h2=v) : v=v1+v2 ∧ h1=h2 := by
  have hv : v=v1+v2 := by
    apply mul_left_cancel₀ (by positivity : r*g≠0)
    linarith
  refine ⟨hv, ?_⟩
  apply mul_left_cancel₀ (ne_of_gt ha)
  linarith
#print axioms displaced_equal
end PhysicsPilot.Range0101_0150.N0132
