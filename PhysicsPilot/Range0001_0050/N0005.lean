import Mathlib.Tactic
/-! AAPT 2025 PhysicsBowl Q7, p.3.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=3
SI: distance d in metres, time t in seconds; uncertainties sd, st in the same units.
For small independent random errors, the first-order linearized speed error has
coefficients 1/t and -d/t²; variances add (zero covariance). This is not an exact
nonlinear statistical confidence interval. Derive the linearization by an exact
difference identity, then the source standard uncertainty and numerical enclosure. -/
namespace PhysicsPilot.Range0001_0050.N0005
open BigOperators Finset

theorem linearization (d t ed et : ℝ) (ht : t ≠ 0) (hnext : t+et ≠ 0) :
    (d+ed)/(t+et)-d/t =
      ed/t-d*et/t^2 - et*(ed/t-d*et/t^2)/(t+et) := by
  field_simp
  ring

noncomputable def variance (d t sd st : ℝ) : ℝ := (sd/t)^2 + (d*st/t^2)^2

/-- Finite joint weighted second moments of centered errors: independence
implies zero cross moment. This identity does not assume the variance result. -/
theorem independent_variance {ι : Type*} [Fintype ι]
    (weight ed et : ι→ℝ) (d t sd st : ℝ)
    (hd : ∑ i, weight i*(ed i)^2 = sd^2)
    (ht : ∑ i, weight i*(et i)^2 = st^2)
    (hcross : ∑ i, weight i*ed i*et i = 0) :
    (∑ i, weight i*(ed i/t-d*et i/t^2)^2) = variance d t sd st := by
  calc
    _ = ∑ i, ((weight i*(ed i)^2)*(1/t)^2 +
      (weight i*(et i)^2)*(d/t^2)^2 -
      (weight i*ed i*et i)*(2*(1/t)*(d/t^2))) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = (∑ i, weight i*(ed i)^2)*(1/t)^2 +
        (∑ i, weight i*(et i)^2)*(d/t^2)^2 -
        (∑ i, weight i*ed i*et i)*(2*(1/t)*(d/t^2)) := by
      rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←sum_mul,←sum_mul]
    _ = variance d t sd st := by rw [hd,ht,hcross]; unfold variance; ring

theorem relative_variance (d t sd st : ℝ) (hd : d ≠ 0) (ht : t ≠ 0) :
    variance d t sd st / (d/t)^2 = (sd/d)^2+(st/t)^2 := by
  unfold variance
  field_simp
  ring

theorem solution (u : ℝ) (hu : 0 ≤ u) (hv : u^2=variance 5 1 (1/10) (1/50)) :
    u=Real.sqrt (1/50) ∧ (14/100:ℝ)<u ∧ u<(15/100:ℝ) := by
  norm_num [variance] at hv
  have hs : (Real.sqrt (1/50:ℝ))^2=1/50 := Real.sq_sqrt (by norm_num)
  have hp : 0≤Real.sqrt (1/50:ℝ) := Real.sqrt_nonneg _
  constructor
  · nlinarith [sq_nonneg (u-Real.sqrt (1/50:ℝ))]
  constructor
  · by_contra! h; nlinarith
  · by_contra! h; nlinarith

#print axioms linearization
#print axioms independent_variance
#print axioms relative_variance
#print axioms solution
end PhysicsPilot.Range0001_0050.N0005
