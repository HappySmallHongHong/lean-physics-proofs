import Mathlib.Tactic
/-! AAPT PhysicsBowl 2022 Q29Erratum, p.6. Scope correction: pedal tangential speed is distinct from bike translational speed. The official P=Fv arithmetic identifies equivalent translational force, not unique force on pedals. Constant mean tangential ideal model.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=6 -/
namespace PhysicsBatch06.PB2022Q29Erratum
theorem equivalent (P v F:ℝ) (hv:0<v) (power:P=F*v) : F=P/v := by
  exact (eq_div_iff hv.ne').2 power.symm
theorem counterexample :
    ∃ u₁ u₂ F₁ F₂:ℝ,
      0<u₁ ∧ 0<u₂ ∧ 0<F₁ ∧ 0<F₂ ∧ F₁≠F₂ ∧
      F₁*u₁=500 ∧ F₂*u₂=500 ∧ F₁≠500/8 ∧ F₂≠500/8 := by
  exact ⟨2,4,250,125,by norm_num⟩
#print axioms equivalent
#print axioms counterexample
end PhysicsBatch06.PB2022Q29Erratum
