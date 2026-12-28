import Mathlib.Tactic
/-! AAPT 2015 Q43 p10 official answer p6. Planar momentum x=24,
mass4kg, kinetic energy100J. The stated data determine |p_y| but not its
sign; choice B is the positive magnitude. No y-direction premise given.
Separate local sign-ambiguity companion, not a new main model. -/
namespace PhysicsBatch12.PB2015Q43Erratum
theorem sign_ambiguity (p : ℝ) :
    (100=(24^2+p^2)/(2*4) ↔ p=Real.sqrt 224 ∨ p= -Real.sqrt 224) := by
  have hs : (Real.sqrt 224)^2 = (224:ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have hfac : (p-Real.sqrt 224)*(p+Real.sqrt 224)=0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1|h2
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl) <;> nlinarith
theorem both_signs :
    0<Real.sqrt 224 ∧ -Real.sqrt 224<0 ∧
    (100:ℝ)=(24^2+(Real.sqrt 224)^2)/(2*4) ∧
    (100:ℝ)=(24^2+(-Real.sqrt 224)^2)/(2*4) := by
  have hpos : 0<Real.sqrt 224 := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt 224)^2 = (224:ℝ) := Real.sq_sqrt (by norm_num)
  exact ⟨hpos,neg_neg_of_pos hpos,by nlinarith,by nlinarith⟩
#print axioms sign_ambiguity
#print axioms both_signs
end PhysicsBatch12.PB2015Q43Erratum
