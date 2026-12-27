import Mathlib.Tactic
namespace PhysicsPilot.Batch08.HugginsKraemerIntercept
-- https://www.mdpi.com/2073-4360/18/15/1850 Eqs3,4. Two fitted line models,
-- not an assertion that relative viscosity minus one equals the specific reading.
theorem common_intercept (v kH kK c : ℝ) :
    (v+kH*v^2*0=v-kK*v^2*0) ∧
    (v+kH*v^2*c)-(v-kK*v^2*c)=(kH+kK)*v^2*c := by constructor <;> ring
theorem identify_from_two (v kH kK c1 c2 h1 h2 q1 q2 : ℝ)
    (hc : c1≠c2) (hv : v≠0)
    (hh1 : h1=v+kH*v^2*c1) (hh2 : h2=v+kH*v^2*c2)
    (hq1 : q1=v-kK*v^2*c1) (hq2 : q2=v-kK*v^2*c2) :
    v=(h1*c2-h2*c1)/(c2-c1) ∧
    v=(q1*c2-q2*c1)/(c2-c1) ∧
    kH=(h2-h1)/(v^2*(c2-c1)) ∧ kK=(q1-q2)/(v^2*(c2-c1)) := by
  have hd : c2-c1≠0 := sub_ne_zero.mpr (Ne.symm hc)
  have hden : v^2*(c2-c1)≠0 := mul_ne_zero (pow_ne_zero 2 hv) hd
  rw [hh1,hh2,hq1,hq2]
  refine ⟨(eq_div_iff hd).2 (by ring), (eq_div_iff hd).2 (by ring),
    (eq_div_iff hden).2 (by ring), (eq_div_iff hden).2 (by ring)⟩
#print axioms identify_from_two
#print axioms common_intercept
end PhysicsPilot.Batch08.HugginsKraemerIntercept
