import Mathlib.Tactic
namespace PhysicsPilot.Batch09.AntoinePatilSaline
-- https://www.mdpi.com/2073-4360/16/16/2335 Eq3 natural log saturation model,
-- Eq4 Patil reciprocal-temperature polynomial at fixed molality (log convention as printed).
theorem antoine_gap (A B C t1 t2 : ℝ) (h1 : C+t1≠0) (h2 : C+t2≠0) :
    (A-B/(C+t2))-(A-B/(C+t1)) = B*(t2-t1)/((C+t1)*(C+t2)) := by
  field_simp
  ring
theorem patil_gap (A B C t1 t2 : ℝ) (h1 : t1≠0) (h2 : t2≠0) :
    (A+B/t2+C/t2^2)-(A+B/t1+C/t1^2) =
      (t1-t2)*(B*t1*t2+C*(t1+t2))/(t1^2*t2^2) := by
  field_simp
  ring
#print axioms antoine_gap
#print axioms patil_gap
end PhysicsPilot.Batch09.AntoinePatilSaline
