import Mathlib.Tactic
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2012.pdf#page=7
AAPT PhysicsBowl 2012 Q31 p7, official p3. Fixed collinear point charges, pairwise energy; nonzero outer charge. -/
namespace PhysicsPilot.Range0251_0300.N0265
theorem zero_energy (k R Q q : ℝ) (hk:0<k) (hR:0<R) :
    k*Q^2/R + k*Q*q/(R/2) + k*q*Q/(R/2)=0 ↔ Q=0 ∨ q= -Q/4 := by
  constructor
  · intro h
    field_simp [hR.ne'] at h
    have h1 : k*Q*(Q+4*q)=0 := by linear_combination h
    rcases mul_eq_zero.mp h1 with h2|h2
    · exact Or.inl ((mul_eq_zero.mp h2).resolve_left hk.ne')
    · exact Or.inr (by linarith)
  · rintro (rfl|rfl)
    · simp
    · field_simp [hR.ne']; ring
theorem nonzero_outer (k R Q q : ℝ) (hk:0<k) (hR:0<R) (hQ:Q≠0)
    (h:k*Q^2/R+k*Q*q/(R/2)+k*q*Q/(R/2)=0) : q= -Q/4 :=
  ((zero_energy k R Q q hk hR).mp h).resolve_left hQ
#print axioms zero_energy
#print axioms nonzero_outer
end PhysicsPilot.Range0251_0300.N0265
