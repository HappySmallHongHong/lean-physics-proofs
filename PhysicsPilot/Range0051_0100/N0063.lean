import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! A Parametric Study of a Solar-Assisted House Heating System with a Seasonal
Underground Thermal Energy Storage Tank, Sustainability 12 (2020) 8686,
Eqs.(1),(2), https://www.mdpi.com/2071-1050/12/20/8686
Source evacuated-tube collector heat-removal factor:
F_R=C/(AU)(1−exp(−AUF'/C)), C=mass flow × heat capacity.
For all positive parameters, 0<F_R<F'; derive the sign and strict bound
on useful heat gain under a positive theoretical gain.
-/
namespace PhysicsPilot.Range0051_0100.N0063

noncomputable def removal (C A U F : ℝ) :=
  C/(A*U)*(1-Real.exp (-(A*U*F/C)))

theorem removal_bounds (C A U F : ℝ)
    (hC : 0<C) (hA : 0<A) (hU : 0<U) (hF : 0<F) :
    0<removal C A U F ∧ removal C A U F<F := by
  let x := A*U*F/C
  have hx : 0<x := by dsimp [x]; positivity
  have hE : Real.exp (-x)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hE' : 1-x<Real.exp (-x) := by
    have H := Real.add_one_lt_exp (show -x≠0 by linarith)
    linarith
  have hmul : C/(A*U)*x=F := by
    dsimp [x]
    field_simp [ne_of_gt hC,ne_of_gt hA,ne_of_gt hU]; ring
  change 0<C/(A*U)*(1-Real.exp (-x)) ∧ C/(A*U)*(1-Real.exp (-x))<F
  refine ⟨mul_pos (by positivity) (sub_pos.mpr hE),?_⟩
  rw [← hmul]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem useful_gain_bound (C A U F absorptance irradiance Tin Tamb : ℝ)
    (hC : 0<C) (hA : 0<A) (hU : 0<U) (hF : 0<F)
    (hG : 0<absorptance*irradiance-U*(Tin-Tamb)) :
    let Q := A*removal C A U F*(absorptance*irradiance-U*(Tin-Tamb))
    0<Q ∧ Q<A*F*(absorptance*irradiance-U*(Tin-Tamb)) := by
  obtain ⟨hR,hR'⟩ := removal_bounds C A U F hC hA hU hF
  dsimp
  exact ⟨by positivity, mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hR' hA) hG⟩

#print axioms removal_bounds
#print axioms useful_gain_bound
end PhysicsPilot.Range0051_0100.N0063
