import Mathlib.Tactic
/-! Thurow–Krüger–Stoll (2009), DOI10.1155/2009/198732, optical depth-of-field model pp3–4,
Eq(7),(10), near/far limits. Pure paraxial thin-lens optics, distances in same length units,
aperture N dimensionless and acceptable circle of confusion c>0. No claim of experimental
image calibration or liquid properties. Image distance f*u/(u−f), cone diameter D=f/N.
https://downloads.hindawi.com/journals/jamc/2009/198732.pdf#page=4 -/
namespace PhysicsPilot.Range0001_0050.N0022
noncomputable def imageDist (f u : ℝ) := f*u/(u-f)
noncomputable def blur (f N g u : ℝ) := (f/N)*|imageDist f g/imageDist f u-1|
noncomputable def hyper (f N c : ℝ) := f^2/(N*c)

theorem blurFormula (f N g u : ℝ) (hf : 0<f) (_hN : 0<N) (hg : f<g) (hu : f<u) :
    blur f N g u = f^2*|g-u|/(N*u*(g-f)) := by
  have hU : 0<u := by linarith
  have hG : 0<g := by linarith
  have hden : 0 < imageDist f u := by unfold imageDist; exact div_pos (mul_pos hf hU) (sub_pos.mpr hu)
  have he : imageDist f g/imageDist f u-1=f*(u-g)/(u*(g-f)) := by
    apply (div_sub_one (ne_of_gt hden)).trans
    apply (div_eq_div_iff hden.ne' (mul_ne_zero hU.ne' (ne_of_gt (sub_pos.mpr hg)))).2
    unfold imageDist
    field_simp [hf.ne',hU.ne',ne_of_gt (sub_pos.mpr hg),ne_of_gt (sub_pos.mpr hu)]
    ring
  unfold blur
  rw [he,abs_div,abs_mul,abs_of_pos hf,abs_of_pos (show 0<u*(g-f) by exact mul_pos hU (sub_pos.mpr hg)),abs_sub_comm u g]
  field_simp [hU.ne',ne_of_gt hg]
  ring

theorem nearFar (f N c g u : ℝ) (hf : 0<f) (hN : 0<N) (hc : 0<c) (hg : f<g) (hu : f<u)
    (hfar : g-f<hyper f N c) :
    blur f N g u≤c ↔
    g*hyper f N c/(hyper f N c+(g-f))≤u ∧
    u≤g*hyper f N c/(hyper f N c-(g-f)) := by
  have hp : 0<hyper f N c := by unfold hyper; positivity
  have hu0 : 0<u := by linarith
  have hd : 0<N*u*(g-f) := mul_pos (mul_pos hN hu0) (sub_pos.mpr hg)
  have hdp : 0<hyper f N c+(g-f) := add_pos hp (sub_pos.mpr hg)
  have hdm : 0<hyper f N c-(g-f) := by linarith
  rw [blurFormula f N g u hf hN hg hu]
  rw [div_le_iff₀ hd]
  have hF : 0<f^2 := sq_pos_of_pos hf
  have hmul : f^2=(N*c)*hyper f N c := by unfold hyper; field_simp
  have h1 : f^2*|g-u|≤c*(N*u*(g-f)) ↔ hyper f N c*|g-u|≤u*(g-f) := by
    rw [hmul]
    constructor <;> intro h
    · have hh : (N*c)*(hyper f N c*|g-u|)≤(N*c)*(u*(g-f)) := by nlinarith
      exact (mul_le_mul_left (show 0<N*c by positivity)).mp hh
    · have hh := mul_le_mul_of_nonneg_left h (show 0≤N*c by positivity)
      nlinarith
  rw [h1, mul_comm (hyper f N c) _, ← le_div_iff₀ hp,abs_le]
  rw [div_le_iff₀ hdp,le_div_iff₀ hdm]
  constructor
  · rintro ⟨h1,h2⟩
    have h1' := (neg_le.mp h1)
    have h1'' := (le_div_iff₀ hp).mp h1'
    have h2' := (le_div_iff₀ hp).mp h2
    constructor <;> nlinarith
  · rintro ⟨h1,h2⟩
    constructor
    · apply neg_le.mpr
      apply (le_div_iff₀ hp).2
      nlinarith
    · apply (le_div_iff₀ hp).2
      nlinarith
#print axioms blurFormula
#print axioms nearFar
end PhysicsPilot.Range0001_0050.N0022
