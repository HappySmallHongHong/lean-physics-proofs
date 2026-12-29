import Mathlib.Tactic
/- AAPT 2014 Q36 p8, solution p4. Paraxial concave mirror f>0, real object
distance p>0, finite signed image distance q. Reachable image range exactly
q<0 or q>f; each realized by unique positive p. -/
namespace PhysicsPilot.Range0201_0250.N0236
theorem image_range (f q : ℝ) (hf : 0<f) :
    (∃ p:ℝ, 0<p ∧ f*(p+q)=p*q) ↔ q<0 ∨ f<q := by
  constructor
  · rintro ⟨p,hp,he⟩
    by_cases hq:q<0
    · exact Or.inl hq
    · right
      by_contra! h
      have hn : 0≤q := le_of_not_gt hq
      have hnp := mul_nonneg hp.le (show 0≤f-q by linarith)
      have hnf := mul_nonneg hf.le hn
      have hstrict : 0<f*p := by positivity
      by_cases h0:q=0
      · rw [h0] at he
        nlinarith
      · have hpp : 0<f*q := mul_pos hf (lt_of_le_of_ne hn (Ne.symm h0))
        nlinarith
  · intro h
    have hd:q-f≠0 := by rcases h with h|h <;> linarith
    refine ⟨f*q/(q-f),?_,?_⟩
    · rcases h with h|h
      · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hf h) (by linarith)
      · have hq : 0<q := lt_trans hf h
        exact div_pos (mul_pos hf hq) (by linarith)
    · field_simp [hd]
      ring
theorem unique_object (f q p p' : ℝ) (hf:0<f)
    (hp:0<p) (_hp':0<p')
    (h:f*(p+q)=p*q) (h':f*(p'+q)=p'*q) :
    p=p' := by
  have hr := (image_range f q hf).mp ⟨p,hp,h⟩
  have hn : q-f≠0 := by rcases hr with hq|hq <;> linarith
  have hh:(p-p')*(q-f)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)
#print axioms image_range
#print axioms unique_object
end PhysicsPilot.Range0201_0250.N0236
