import Mathlib.Tactic
/-! Source-local numerical typo: AAPT PhysicsBowl 2021 official solutions p.3, Q46.
https://www.aapt.org/Programs/PhysicsBowl/upload/2021-Answers-with-solutions-2.pdf#page=3
The source answer A (400 J) is correct; the displayed 0.8 is the temperature ratio,
not Carnot efficiency. Approximate Kelvin conversion +273 as intended. -/
namespace PhysicsBatch07.PB2021Q46Erratum
theorem intended_temperature_ratio :
    (527+273:ℝ)/(727+273)=4/5 ∧
    1-(527+273:ℝ)/(727+273)=1/5 ∧
    2000*(1-(527+273:ℝ)/(727+273))=400 ∧ (4/5:ℝ)*2000=1600 := by norm_num
theorem exact_offset :
    399<(2000:ℝ)*(1-(527+27315/100)/(727+27315/100)) ∧
    (2000:ℝ)*(1-(527+27315/100)/(727+27315/100))<400 := by norm_num
#print axioms intended_temperature_ratio
#print axioms exact_offset
end PhysicsBatch07.PB2021Q46Erratum
