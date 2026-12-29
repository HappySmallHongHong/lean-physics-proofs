import Mathlib.Tactic
/-! AAPT PhysicsBowl 2026 Q46 p.10. Ideal DC resistors R1,R2>0 in ohms.
Series resistance S=R1+R2, parallel P=R1 R2/S. Recover ordered components
for S=72 and P=16; general discriminant identity and positivity.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=10 -/
namespace PhysicsPilot.Range0001_0050.N0041
theorem difference (x y S P : ℝ) (hx : 0<x) (hy : 0<y)
    (hs : S=x+y) (hp : P=x*y/(x+y)) : (y-x)^2=S^2-4*S*P := by
  have hd : 0<x+y := by positivity
  have h := (eq_div_iff hd.ne').mp hp
  rw [hs]; linear_combination 4*h
theorem source (x y : ℝ) (hx : 0<x) (_hy : 0<y) (hxy : x<y)
    (hs : x+y=72) (hp : x*y/(x+y)=16) : x=24 ∧ y=48 := by
  rw [hs] at hp
  have hprod : x*y=1152 := by linarith [(div_eq_iff (by norm_num : (72:ℝ)≠0)).mp hp]
  have hdiff : (y-x)^2=24^2 := by nlinarith [sq_nonneg (x+y-72)]
  have hf : (y-x-24)*(y-x+24)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with h|h
  · constructor <;> linarith
  · linarith
#print axioms difference
#print axioms source
end PhysicsPilot.Range0001_0050.N0041
