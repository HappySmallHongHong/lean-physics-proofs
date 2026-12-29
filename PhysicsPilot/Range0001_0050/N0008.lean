import Mathlib.Tactic
/-! AAPT 2025 PhysicsBowl Q22, p.6.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=6
DC ideal network as drawn: one series resistor 8 Ω, then parallel branches
12 Ω and 6 Ω. Measured current along 12 Ω branch is 2 A. SI volts, amperes,
ohms; common node-to-node branch voltage, KCL, Ohm law, KVL. Derive all
branch quantities and source voltage, including uniqueness and feasibility. -/
namespace PhysicsPilot.Range0001_0050.N0008

theorem network (rs ra rb ia ib it vb vs : ℝ) (hb : rb≠0)
    (ha : vb=ra*ia) (hbr : vb=rb*ib) (hkcl : it=ia+ib)
    (hkvl : vs=rs*it+vb) :
    ib=ra*ia/rb ∧ it=ia+ra*ia/rb ∧
    vs=rs*(ia+ra*ia/rb)+ra*ia := by
  have h : ib=ra*ia/rb := by
    apply (eq_div_iff hb).mpr
    linarith [show ib*rb=rb*ib by ring]
  rw [h] at hkcl
  rw [hkcl,ha] at hkvl
  exact ⟨h,hkcl,hkvl⟩

theorem solution (ib it vb vs : ℝ) (ha : vb=12*2) (hb : vb=6*ib)
    (hkcl : it=2+ib) (hkvl : vs=8*it+vb) :
    ib=4 ∧ it=6 ∧ vb=24 ∧ vs=72 := by
  have h := network 8 12 6 2 ib it vb vs (by norm_num) ha hb hkcl hkvl
  norm_num at h ha
  exact ⟨h.1,h.2.1,ha,h.2.2⟩

theorem model : ∃ ib it vb vs : ℝ, vb=12*2 ∧ vb=6*ib ∧
    it=2+ib ∧ vs=8*it+vb := by
  exact ⟨4,6,24,72,by norm_num⟩

#print axioms network
#print axioms solution
#print axioms model
end PhysicsPilot.Range0001_0050.N0008
