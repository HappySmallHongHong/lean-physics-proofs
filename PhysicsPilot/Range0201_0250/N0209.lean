import Mathlib.Tactic
/-! AAPT 2015 Q34 p8. Thin lens pair f=10cm, first object distance15cm.
Second lens coordinate x. Signed object/image distance, exclude x=30 and x=40. -/
namespace PhysicsPilot.Range0201_0250.N0209
theorem regimes (x q mag : ℝ) (h30 : x≠30) (_h40 : x≠40)
    (hlens : (x-40)*q=10*(x-30)) (hm : mag*(x-30)=2*q) :
    ((x<30) → 0<q ∧ mag<0) ∧
    ((30<x ∧ x<40) → q<0 ∧ mag<0) ∧
    (40<x → 0<q ∧ 0<mag) := by
  have hmag : (x-40)*mag=20 := by
    have h : ((x-40)*mag-20)*(x-30)=0 := by nlinarith [congrArg (fun z : ℝ => z*(x-40)) hm]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by exact sub_ne_zero.mpr h30))
  have negmag (h : x<40) : mag<0 := by
    by_contra! hn
    nlinarith [mul_nonneg hn (show 0≤40-x by linarith)]
  refine ⟨?_,?_,?_⟩
  · intro h
    refine ⟨?_,negmag (by linarith)⟩
    by_contra! hn
    nlinarith [mul_nonneg (show 0≤-q by linarith) (show 0≤40-x by linarith)]
  · rintro ⟨h,h'⟩
    refine ⟨?_,negmag h'⟩
    by_contra! hn
    nlinarith [mul_nonneg hn (show 0≤40-x by linarith)]
  · intro h
    constructor
    · by_contra! hn
      nlinarith [mul_nonneg (show 0≤-q by linarith) (show 0≤x-40 by linarith)]
    · by_contra! hn
      nlinarith [mul_nonneg (show 0≤-mag by linarith) (show 0≤x-40 by linarith)]
#print axioms regimes
end PhysicsPilot.Range0201_0250.N0209
