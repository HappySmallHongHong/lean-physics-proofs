import Mathlib.Tactic
/-! Water 14 (2022) 2111 Eq.(5), Green-Ampt cumulative infiltration under ideal wetting-front assumptions.
https://www.mdpi.com/2073-4441/14/13/2111
I=Ks*t+λ log(1+I/λ), with λ>0, Ks>0 and I≥0.
λ=(h+h_f)(θ_s−θ_o) is fixed positive here. Deduce uniqueness and positive time,
no inference about coupled irrigation system performance. -/
namespace PhysicsBatch07.GreenAmptInfiltration
noncomputable def residual (L I : ℝ) : ℝ := I-L*Real.log (1+I/L)
theorem growth (L I J : ℝ) (hL:0<L) (hI:0≤I) (hIJ:I<J) :
    residual L I<residual L J := by
  have hJ:0≤J := le_trans hI (le_of_lt hIJ)
  have hp:0<1+I/L := by positivity
  have hq:0<1+J/L := by positivity
  have hr:1<(1+J/L)/(1+I/L) := by
    apply (lt_div_iff₀ hp).2
    have h:=div_lt_div_of_pos_right hIJ hL
    linarith
  have hlog:=Real.log_lt_sub_one_of_pos (by linarith : 0<(1+J/L)/(1+I/L)) (ne_of_gt hr)
  rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp)] at hlog
  have hrb:(1+J/L)/(1+I/L)-1=(J-I)/(L+I) := by
    have hd:0<L+I := by positivity
    field_simp
  rw [hrb] at hlog
  have hmult:=mul_lt_mul_of_pos_left hlog hL
  have hbound:L*((J-I)/(L+I))≤J-I := by
    have hd:0<L+I:=by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hI (sub_nonneg.mpr (le_of_lt hIJ))]
  unfold residual
  linarith
theorem unique_infiltration (L K t I J : ℝ) (hL:0<L) (hI:0≤I) (hJ:0≤J)
    (h1:I=K*t+L*Real.log (1+I/L)) (h2:J=K*t+L*Real.log (1+J/L)) : I=J := by
  have h : residual L I=residual L J := by unfold residual; linarith
  rcases lt_trichotomy I J with hlt|heq|hgt
  · have := growth L I J hL hI hlt; linarith
  · exact heq
  · have := growth L J I hL hJ hgt; linarith
theorem time_positive (L K t I : ℝ) (hL:0<L) (hK:0<K) (hI:0<I)
    (h:I=K*t+L*Real.log (1+I/L)) : 0<t := by
  have hpos := growth L 0 I hL (by norm_num) hI
  simp [residual] at hpos
  nlinarith
#print axioms growth
#print axioms unique_infiltration
#print axioms time_positive
end PhysicsBatch07.GreenAmptInfiltration
