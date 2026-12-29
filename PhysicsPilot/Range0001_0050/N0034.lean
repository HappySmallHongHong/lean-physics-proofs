import Mathlib.Tactic
/-! AAPT PhysicsBowl 2026 Q8 p.3, ideal elevator scale with equal and opposite
vertical accelerations. Positive mass m (kg), g,a in m/s², 0≤a<g so contact
is maintained. Newton-law readings in N. Ratio independent of mass.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=3 -/
namespace PhysicsPilot.Range0001_0050.N0034
theorem ratio (m g a up dn : ℝ) (hm : 0<m) (hg : a<g) (_ha : 0≤a)
    (hu : up=m*(g+a)) (hd : dn=m*(g-a)) :
    0<dn ∧ up/dn=(g+a)/(g-a) := by
  have hp : 0<g-a := sub_pos.mpr hg
  constructor
  · rw [hd]; positivity
  · rw [hu,hd]
    field_simp [hm.ne',hp.ne']
    ring
theorem source (up dn : ℝ) (hu : up=70*(10+1.5)) (hd : dn=70*(10-1.5)) :
    up=805 ∧ dn=595 ∧ up/dn=23/17 := by
  rw [hu,hd]; norm_num
#print axioms ratio
#print axioms source
end PhysicsPilot.Range0001_0050.N0034
