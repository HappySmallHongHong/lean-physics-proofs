import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://trc.nist.gov/TDE/TDE_Help/Eqns-Pure-DensityLG/Rackett.htm
namespace PhysicsPilot.Range0351_0400.N0397
noncomputable section

-- Unitless generalized normalized correlation, no material constants.
def r (B N t : ℝ) := B^(-(1-t)^N)
theorem endpoints (B N : ℝ) (hB : 0<B) (hN : 0<N) : r B N 1=1 ∧ r B N 0=B⁻¹ := by
  unfold r
  simp [Real.zero_rpow (ne_of_gt hN), Real.rpow_neg hB.le]
theorem decreasing (B N t u : ℝ) (hB : 0<B) (hB1 : B<1) (hN : 0<N)
    (hu : u≤1) (htu : t<u) : r B N u<r B N t := by
  unfold r
  apply Real.rpow_lt_rpow_of_exponent_gt hB hB1
  have hh := Real.rpow_lt_rpow (show 0≤1-u by linarith) (show 1-u<1-t by linarith) hN
  linarith
theorem bounded (B N t : ℝ) (hB : 0<B) (hB1 : B<1) (hN : 0<N)
    (ht : 0≤t) (ht1 : t≤1) : 1≤r B N t ∧ r B N t≤B⁻¹ := by
  have he := endpoints B N hB hN
  constructor
  · rcases eq_or_lt_of_le ht1 with h|h
    · simp [h,he.1]
    · exact (he.1 ▸ decreasing B N t 1 hB hB1 hN le_rfl h).le
  · rcases eq_or_lt_of_le ht with h|h
    · simp [← h,he.2]
    · exact (he.2 ▸ decreasing B N 0 t hB hB1 hN ht1 h).le
theorem logarithmic_inverse (B N t : ℝ) (hB : 0<B) (hB1 : B<1) :
    Real.log (r B N t)/Real.log B= -(1-t)^N := by
  unfold r
  rw [Real.log_rpow hB]
  have hn : Real.log B≠0 := ne_of_lt (Real.log_neg hB hB1)
  field_simp [hn]

end
#print axioms endpoints
#print axioms decreasing
#print axioms bounded
#print axioms logarithmic_inverse
end PhysicsPilot.Range0351_0400.N0397
