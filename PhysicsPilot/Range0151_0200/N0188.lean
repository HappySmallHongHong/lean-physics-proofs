import Mathlib.Tactic
/-! 2016 Q31 p7, diagram: bulb1 in series with parallel (2,3 series) and 4.
Positive identical ohmic R and battery E, opening branch2. Ideal DC model. -/
namespace PhysicsPilot.Range0151_0200.N0188
theorem voltage_change (E R i1 i23 i4 j1 j4 x y : ℝ) (hE : 0<E) (_hR : 0<R)
    (hpreK : i1=i23+i4) (hpreA : x=2*R*i23) (hpreB : x=R*i4)
    (hpreV : E=R*i1+x) (hpostK : j1=j4) (hpostA : y=R*j4)
    (hpostV : E=R*j1+y) :
    R*i1=3*E/5 ∧ x=2*E/5 ∧ R*j1=E/2 ∧ y=E/2 ∧ R*j1<R*i1 ∧ x<y := by
  have h1 : R*i1=R*i23+R*i4 := by rw [hpreK];ring
  have hp : x=2*E/5 := by linarith
  have h2 : R*j1=y := by rw [hpostK,hpostA]
  have hq : y=E/2 := by linarith
  constructor; linarith
  constructor; exact hp
  constructor; linarith
  constructor; exact hq
  constructor <;> linarith
theorem witness : ∃ i1 i23 i4 j1 j4 x y : ℝ,
    i1=i23+i4 ∧ x=2*1*i23 ∧ x=1*i4 ∧ 10=1*i1+x ∧
    j1=j4 ∧ y=1*j4 ∧ 10=1*j1+y := by
  exact ⟨6,2,4,5,5,4,5,by norm_num⟩
#print axioms voltage_change
#print axioms witness
end PhysicsPilot.Range0151_0200.N0188
