import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://iopscience.iop.org/article/10.3847/1538-4357/aa6e4d/pdf#page=2
namespace PhysicsPilot.Range0351_0400.N0388
noncomputable section

def W (V B R : ℝ) := V-R*(B-V)
theorem extinction_invariant (v b R E : ℝ) :
    W (v+R*E) (b+(R+1)*E) R=W v b R := by
  unfold W
  ring
theorem coefficient_bias (v b R r E : ℝ) :
    W (v+R*E) (b+(R+1)*E) r-W v b r=(R-r)*E := by
  unfold W
  ring
theorem unique_coefficient (v b R r E : ℝ) (hE : E≠0) :
    W (v+R*E) (b+(R+1)*E) r=W v b r ↔ r=R := by
  have hh := coefficient_bias v b R r E
  constructor
  · intro h
    rw [h,sub_self] at hh
    have h0 : (R-r)*E=0 := hh.symm
    rcases mul_eq_zero.mp h0 with h1|h2
    · linarith
    · contradiction
  · intro h
    subst r
    exact extinction_invariant v b R E

end
#print axioms extinction_invariant
#print axioms coefficient_bias
#print axioms unique_coefficient
end PhysicsPilot.Range0351_0400.N0388
