import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! AAPT 2017 Q46 p11: ideal widely separated conducting spheres, Rx>Ry>0, equal initial +Q. After joining, total charge conserved and potential Q/R equal; final charges on X,Y respectively above/below initial. Negative electrons correspond to movement X→Y; not a finite-distance electrostatic field solution. -/
namespace PhysicsPilot.Range0151_0200.N0174
theorem charge (x y Q X Y : ℝ) (hy : 0<y) (hxy : y<x) (hQ : 0<Q)
    (h : X+Y=2*Q) (he : X*y=Y*x) :
    X=2*Q*x/(x+y) ∧ Y=2*Q*y/(x+y) ∧ Q<X ∧ Y<Q := by
  have hp : 0<x+y := by linarith
  have hx : X*(x+y)=2*Q*x := by linear_combination x*h+he
  have hyy : Y*(x+y)=2*Q*y := by linear_combination y*h-he
  have hpos : 0<Q*(x-y) := mul_pos hQ (sub_pos.mpr hxy)
  refine ⟨(eq_div_iff hp.ne').2 hx,(eq_div_iff hp.ne').2 hyy,?_,?_⟩
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp.le]
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp.le]
#print axioms charge
end PhysicsPilot.Range0151_0200.N0174
