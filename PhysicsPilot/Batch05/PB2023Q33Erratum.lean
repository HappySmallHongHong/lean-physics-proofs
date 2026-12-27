import Mathlib.Tactic
/-! AAPT PhysicsBowl 2023 Q33 p.7. Printed power is 104 kW with all three
digits at baseline; official worked solution substitutes 10^7 W (i.e. 10^4 kW).
Compare both readings under the same ideal fixed-voltage resistive loss model.
This is source-local notation inconsistency, not an engineering design.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=7
https://aapt.org/Programs/PhysicsBowl/upload/2023-Answers-with-solutions-2.pdf
-/
namespace PhysicsBatch05.PB2023Q33Erratum
theorem literal (I P_loss pct:ℝ) (hi:100000*I=104000)
    (hP:P_loss=21*I^2) (hp:pct*104000=100*P_loss) :
    I=1.04 ∧ P_loss=22.7136 ∧ pct=0.02184 ∧ pct<2.1 := by
  have hI:I=1.04 := by linarith
  rw [hI] at hP
  have hLoss:P_loss=22.7136 := by norm_num at hP ⊢; exact hP
  rw [hLoss] at hp
  have hPct:pct=0.02184 := by linarith
  exact ⟨hI,hLoss,hPct,by linarith⟩
theorem intended (I P_loss pct:ℝ) (hi:100000*I=10000000)
    (hP:P_loss=21*I^2) (hp:pct*10000000=100*P_loss) :
    I=100 ∧ P_loss=210000 ∧ pct=2.1 := by
  have hI:I=100 := by linarith
  rw [hI] at hP
  have hLoss:P_loss=210000 := by norm_num at hP ⊢; exact hP
  rw [hLoss] at hp
  exact ⟨hI,hLoss,by linarith⟩
#print axioms literal
#print axioms intended
end PhysicsBatch05.PB2023Q33Erratum
