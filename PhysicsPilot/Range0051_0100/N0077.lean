import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Materials 12 (2019) 4217 Eq. 3, p. 5, DOI 10.3390/ma12244217.
Hamilton–Crosser model for relative thermal conductivity of particulate
suspensions. Algebraic properties of the empirical shape-factor model,
not experimental claims at high particle fractions. -/
namespace PhysicsPilot.Range0051_0100.N0077
noncomputable def denominator (p f n x : ℝ) := p+(n-1)*f+x*(f-p)
noncomputable def relative (p f n x : ℝ) :=
  (p+(n-1)*f-(n-1)*x*(f-p))/denominator p f n x

theorem den_pos (p f n x : ℝ) (hp : 0<p) (hf : 0<f)
    (hn : 1<n) (hx : 0≤x) (hx' : x≤1) :
    0<denominator p f n x := by
  unfold denominator
  have h : 0≤(1-x)*p := mul_nonneg (by linarith) hp.le
  have h' : 0≤x*f := mul_nonneg hx hf.le
  have H := mul_pos (sub_pos.mpr hn) hf
  nlinarith

theorem fraction_increases (p f n x y : ℝ) (hf : 0<f) (hp : f<p)
    (hn : 1<n) (hx : 0≤x) (hxy : x<y) (hy : y≤1) :
    relative p f n x < relative p f n y := by
  have hpx : 0<p := lt_trans hf hp
  have hdx := den_pos p f n x hpx hf hn hx (by linarith)
  have hdy := den_pos p f n y hpx hf hn (by linarith) hy
  unfold relative
  apply (div_lt_div_iff₀ hdx hdy).2
  unfold denominator
  have H : 0 < n*(p-f)*(p+(n-1)*f)*(y-x) := by
    have hA : 0<p+(n-1)*f := add_pos hpx (mul_pos (sub_pos.mpr hn) hf)
    exact mul_pos (mul_pos (mul_pos (by linarith : 0<n) (sub_pos.mpr hp)) hA) (sub_pos.mpr hxy)
  nlinarith only [H]

theorem endpoints (p f n : ℝ) (hp : 0<p) (hf : 0<f) (hn : 1<n) :
    relative p f n 0=1 ∧ relative p f n 1=p/f := by
  constructor
  · unfold relative denominator
    simp only [zero_mul,mul_zero,sub_zero,add_zero]
    apply div_self
    exact ne_of_gt (add_pos hp (mul_pos (sub_pos.mpr hn) hf))
  · unfold relative denominator
    have hnf : n ≠ 0 := by linarith
    have H : p+(n-1)*f+1*(f-p)=n*f := by ring
    rw [H]
    field_simp [hnf,ne_of_gt hf]
    ring

#print axioms den_pos
#print axioms fraction_increases
#print axioms endpoints
end PhysicsPilot.Range0051_0100.N0077
