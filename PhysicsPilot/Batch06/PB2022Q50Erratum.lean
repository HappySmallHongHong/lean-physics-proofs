import Mathlib.Tactic
/-! AAPT PhysicsBowl 2022 Q50Erratum, p.11. Sign convention correction: isobaric compression from 2 to 1 m³ at positive standard pressure; work BY gas negative and work ON gas positive. Heat amounts unnecessary for this local work calculation.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=11 -/
namespace PhysicsBatch06.PB2022Q50Erratum
theorem compression (P Vi Vf Wby Won:ℝ) (hP:0<P) (hV:Vf<Vi)
    (work:Wby=P*(Vf-Vi)) (sign:Won= -Wby) :
    Wby<0 ∧ 0<Won := by
  have h : P*(Vf-Vi)<0 := mul_neg_of_pos_of_neg hP (by linarith)
  constructor <;> linarith
theorem answer : (101300:ℝ)*(1-2)= -101300 ∧ -(101300*(1-2):ℝ)=101300 := by norm_num
#print axioms compression
#print axioms answer
end PhysicsBatch06.PB2022Q50Erratum
