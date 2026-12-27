import Mathlib.Tactic
namespace PhysicsPilot.Batch09.OwensWendtFiberSurface
-- https://www.mdpi.com/2073-4360/11/1/34 Eq2, Table3.
-- Probe x=sqrt(polar)/sqrt(dispersive); y=γ_l(1+cos θ)/(2 sqrt(dispersive)).
-- slope and intercept are nonnegative square roots of solid surface components.
theorem distinct_probes : Real.sqrt (51/21.8) ≠ Real.sqrt (30/34) := by
  intro h
  have h1 := Real.sq_sqrt (by norm_num : 0≤(51/21.8:ℝ))
  have h2 := Real.sq_sqrt (by norm_num : 0≤(30/34:ℝ))
  rw [h] at h1
  linarith
theorem fit (p d x1 x2 y1 y2 : ℝ) (hx : x1≠x2)
    (hy1 : y1=p*x1+d) (hy2 : y2=p*x2+d) :
    p=(y2-y1)/(x2-x1) ∧ d=(y1*x2-y2*x1)/(x2-x1) ∧
    p^2+d^2=((y2-y1)/(x2-x1))^2+((y1*x2-y2*x1)/(x2-x1))^2 := by
  have hd : x2-x1≠0 := sub_ne_zero.mpr (Ne.symm hx)
  have hp : p=(y2-y1)/(x2-x1) := (eq_div_iff hd).2 (by rw [hy1,hy2];ring)
  have hi : d=(y1*x2-y2*x1)/(x2-x1) := (eq_div_iff hd).2 (by rw [hy1,hy2];ring)
  exact ⟨hp,hi,by rw [←hp,←hi]⟩
#print axioms distinct_probes
#print axioms fit
end PhysicsPilot.Batch09.OwensWendtFiberSurface
