import Mathlib.Tactic
namespace PhysicsPilot.Range0151_0200.N0157
-- https://www.mdpi.com/2073-4360/17/21/2939 Eq3. Conditional fixed positive C
-- and common limiting glass temperature; no inference of actual mass fractions.
theorem gap_ratio (Tinf C M1 M2 T1 T2 : ℝ) (hC : 0<C) (hm1 : 0<M1) (hm2 : 0<M2)
    (h1 : T1=Tinf-C/M1) (h2 : T2=Tinf-C/M2) :
    Tinf-T1>0 ∧ Tinf-T2>0 ∧ (Tinf-T1)/(Tinf-T2)=M2/M1 ∧
    M2=C/(Tinf-T2) := by
  rw [h1,h2]
  have h1p : 0<C/M1 := by positivity
  have h2p : 0<C/M2 := by positivity
  have eq1 : Tinf-(Tinf-C/M1)=C/M1 := by ring
  have eq2 : Tinf-(Tinf-C/M2)=C/M2 := by ring
  rw [eq1,eq2]
  refine ⟨h1p,h2p,?_,?_⟩
  · field_simp
    ring
  · field_simp
#print axioms gap_ratio
end PhysicsPilot.Range0151_0200.N0157
