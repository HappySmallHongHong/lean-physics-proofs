import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Conditional pure power cumulative flux and scale-invariant Petrosian ratio. -/
-- Primary source: https://www.sdss4.org/dr17/algorithms/magnitudes/
namespace PhysicsPilot.Range0351_0400.N0371
noncomputable section

def flux (A p r : ℝ) := A*r^p
def ratio (A p r : ℝ) := (flux A p (1.25*r)-flux A p (0.8*r))/(flux A p r*(1.25^2-0.8^2))
theorem normalized (A p r : ℝ) (hA : 0<A) (hr : 0<r) :
  ratio A p r = ((1.25:ℝ)^p-(0.8:ℝ)^p)/(1.25^2-0.8^2) := by
  unfold ratio flux
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤1.25) hr.le, Real.mul_rpow (by norm_num : (0:ℝ)≤0.8) hr.le]
  have h := ne_of_gt (Real.rpow_pos_of_pos hr p)
  field_simp [ne_of_gt hA,h]
  ring
theorem scale_invariance (A B p r s : ℝ) (hA : 0<A) (hB : 0<B) (hr : 0<r) (hs : 0<s) :
  ratio A p r=ratio B p s := by rw [normalized A p r hA hr,normalized B p s hB hs]
theorem square_profile (A r : ℝ) (hA : 0<A) (hr : 0<r) : ratio A 2 r=1 := by
  rw [normalized A 2 r hA hr]
  norm_num [Real.rpow_natCast]
theorem no_unique_radius (A p r c : ℝ) (hA : 0<A) (hr : 0<r) (hc : ratio A p r=c) :
    ∃ s : ℝ, 0<s ∧ s≠r ∧ ratio A p s=c := by
  refine ⟨2*r,by positivity,by linarith,?_⟩
  rw [←scale_invariance A A p r (2*r) hA hA hr (by positivity),hc]

end
#print axioms normalized
#print axioms scale_invariance
#print axioms square_profile
#print axioms no_unique_radius
end PhysicsPilot.Range0351_0400.N0371
