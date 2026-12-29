import Mathlib.Tactic
/-! AAPT 2015 Q45 p10. Constant charge from disconnected 6µF,12V;
dielectric κ=2 fills half the gap (full area), serial air/dielectric
capacitances 12µF and 24µF. Quasistatic work on field equals ΔU (µJ). -/
namespace PhysicsPilot.Range0201_0250.N0213
theorem insertion (C Q V W : ℝ) (hc:0<C)
    (hs:1/C=1/(12:ℝ)+1/24) (hq:Q=6*12)
    (hv:C*V=Q) (hw:W=Q*(V-12)/2) :
    C=8 ∧ Q=72 ∧ V=9 ∧ W= -108 := by
  have he : C=8 := by
    norm_num at hs
    field_simp [ne_of_gt hc] at hs
    linarith
  subst C
  have hQ : Q=72 := by linarith
  subst Q
  have hV : V=9 := by linarith
  subst V
  norm_num at *
  exact hw
#print axioms insertion
end PhysicsPilot.Range0201_0250.N0213
