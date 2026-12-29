import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Passive stellar quadratic limb-darkening coefficient triangle and square transform. -/
-- Primary source: https://arxiv.org/pdf/1308.0009#page=4
namespace PhysicsPilot.Range0351_0400.N0380
noncomputable section

def valid (u v : ℝ) := 0<u ∧ u+v<1 ∧ 0<u+2*v
def q1 (u v : ℝ) := (u+v)^2
def q2 (u v : ℝ) := u/(2*(u+v))
def u1 (x y : ℝ) := 2*Real.sqrt x*y
def u2 (x y : ℝ) := Real.sqrt x*(1-2*y)
theorem forward (u v : ℝ) (h : valid u v) : 0<q1 u v ∧ q1 u v<1 ∧ 0<q2 u v ∧ q2 u v<1 := by
  rcases h with ⟨hu,h1,h2⟩
  have hs : 0<u+v := by linarith
  unfold q1 q2
  refine ⟨by positivity,?_,by positivity,?_⟩
  · nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+(u+v) by linarith)]
  · apply (div_lt_iff₀ (by positivity : 0<2*(u+v))).mpr
    linarith
theorem backward (x y : ℝ) (hx : 0<x) (hx1 : x<1) (hy : 0<y) (hy1 : y<1) : valid (u1 x y) (u2 x y) := by
  have hs := Real.sqrt_pos.2 hx
  have hs1 : Real.sqrt x<1 := by
    have hh := Real.sq_sqrt hx.le
    by_contra! h
    nlinarith
  unfold valid u1 u2
  exact ⟨by positivity,by nlinarith,by nlinarith [mul_pos hs (sub_pos.mpr hy1)]⟩
theorem inverse_forward (u v : ℝ) (h : valid u v) : u1 (q1 u v) (q2 u v)=u ∧ u2 (q1 u v) (q2 u v)=v := by
  rcases h with ⟨hu,h1,h2⟩
  have hs : 0<u+v := by linarith
  unfold u1 u2 q1 q2
  rw [Real.sqrt_sq hs.le]
  constructor
  · field_simp [ne_of_gt hs]
  · field_simp [ne_of_gt hs]; ring
theorem inverse_backward (x y : ℝ) (hx : 0<x) : q1 (u1 x y) (u2 x y)=x ∧ q2 (u1 x y) (u2 x y)=y := by
  have hs:=Real.sqrt_pos.2 hx
  have he : u1 x y+u2 x y=Real.sqrt x := by unfold u1 u2; ring
  unfold q1 q2
  rw [he,Real.sq_sqrt hx.le]
  constructor
  · rfl
  · unfold u1; field_simp [ne_of_gt hs]

def intensity (u v t : ℝ) := 1-u*t-v*t^2
theorem intensity_positive (u v t : ℝ) (h : valid u v) (ht : 0≤t) (ht1 : t≤1) :
    0 < intensity u v t := by
  rcases h with ⟨hu,h1,h2⟩
  unfold intensity
  have h3 : 0≤1-t := by linarith
  have h4 : 0<u+v*(1+t) := by nlinarith [mul_nonneg hu.le h3, mul_nonneg h2.le (show 0≤1+t by linarith)]
  have h5 : 0≤(1-t)*(u+v*(1+t)) := mul_nonneg h3 h4.le
  nlinarith

end
#print axioms intensity_positive
#print axioms forward
#print axioms backward
#print axioms inverse_forward
#print axioms inverse_backward
end PhysicsPilot.Range0351_0400.N0380
