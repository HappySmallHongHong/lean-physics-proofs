import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/- Source: https://www.mdpi.com/2073-445X/13/4/487
Land 13(4)487 Eq1. Brooks–Corey positive suction αh with saturated plateau θ_s; normalized saturation branch used as paper model. -/
namespace PhysicsPilot.Range0251_0300.N0259
noncomputable def sat (lambda q : ℝ) := if 1≤q then q^(-lambda) else 1
theorem plateau (lambda q : ℝ) (hl:0<lambda) :
    sat lambda q=1 ↔ q≤1 := by
  unfold sat
  split_ifs with h
  · constructor
    · intro hs
      by_contra! hq
      have hv : q^(-lambda)<1 := by
        have h := Real.rpow_lt_rpow_of_neg zero_lt_one hq (neg_neg_of_pos hl)
        simpa using h
      linarith
    · intro hq
      have e : q=1 := le_antisymm hq h
      simp [e]
  · simp [le_of_lt (lt_of_not_ge h)]
theorem strict_unsaturated (lambda q r : ℝ) (hl:0<lambda) (hq:1≤q) (hqr:q<r) :
    sat lambda r<sat lambda q := by
  unfold sat
  rw [if_pos (le_trans hq hqr.le),if_pos hq]
  exact Real.rpow_lt_rpow_of_neg (lt_of_lt_of_le zero_lt_one hq) hqr (neg_neg_of_pos hl)
theorem inverse (lambda q a : ℝ) (hl:0<lambda) (hq:1<q) (_ha:0<a) (h:sat lambda q=a) :
    q=a^(-1/lambda) := by
  unfold sat at h
  rw [if_pos hq.le] at h
  rw [← h,← Real.rpow_mul (by linarith : 0≤q)]
  have he : (-lambda)*(-1/lambda)=1 := by field_simp [hl.ne']
  rw [he,Real.rpow_one]
#print axioms plateau
#print axioms strict_unsaturated
#print axioms inverse
end PhysicsPilot.Range0251_0300.N0259
