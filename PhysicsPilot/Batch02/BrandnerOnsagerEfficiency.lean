import Mathlib.Tactic
/-! Brandner–Seifert, Phys Rev E 91 012121 (2015), arXiv:1501.01224 p3 Eqs(8)–(12).
Positive Onsager coefficients a=Lρρ,b=Lρq,c=Lqρ,d=Lqq with ad>bc,
restricted generating load γ=−bt/a, 0≤t≤1. Linear response efficiency normalized by η_C.
We derive the published maximum and its unique attainment under these explicit conditions.
https://arxiv.org/pdf/1501.01224#page=3 -/
namespace PhysicsBatch02.BrandnerOnsagerEfficiency
noncomputable def r (a b c d : ℝ) := Real.sqrt (1-b*c/(a*d))
noncomputable def eta (a b c d γ : ℝ) := -(a*γ^2+b*γ)/(c*γ+d)
noncomputable def F (s t : ℝ) := t*(1-t)/(1-(1-s^2)*t)

theorem normalized (s t : ℝ) (hs : 0<s) (hs' : s≤1) (ht : 0≤t) (ht' : t≤1) :
    F s t≤1/(1+s)^2 ∧ (F s t=1/(1+s)^2 ↔ t=1/(1+s)) := by
  have hden : 0<1-(1-s^2)*t := by
    have h0 : 0≤1-s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0≤1+s by positivity)]
    have h1 := mul_le_mul_of_nonneg_left ht' h0
    nlinarith [sq_pos_of_pos hs]
  have hq : 0<(1+s)^2 := by positivity
  unfold F
  refine ⟨(div_le_div_iff₀ hden hq).mpr ?_,?_⟩
  · nlinarith [sq_nonneg (1-(1+s)*t)]
  · constructor
    · intro h
      have hh := (div_eq_div_iff hden.ne' hq.ne').mp h
      have hz : (1-(1+s)*t)^2=0 := by nlinarith
      have hf := sq_eq_zero_iff.mp hz
      apply (eq_div_iff (show 1+s≠0 by positivity)).mpr
      nlinarith
    · rintro rfl
      have hden' : 1-(1-s^2)*(1/(1+s))≠0 := ne_of_gt hden
      field_simp [hden',show 1+s≠0 by positivity]
      ring
theorem sourceMaximum (a b c d t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hpd : b*c<a*d) (ht : 0≤t) (ht' : t≤1) :
    eta a b c d (-(b/a)*t) ≤ (b/c)*(1-r a b c d)/(1+r a b c d) ∧
    (eta a b c d (-(b/a)*t) = (b/c)*(1-r a b c d)/(1+r a b c d) ↔
      t=1/(1+r a b c d)) := by
  have hp : 0<a*d := by positivity
  have hq : 0<b*c/(a*d) := by positivity
  have hq' : b*c/(a*d)<1 := (div_lt_one hp).2 hpd
  have hR : 0<r a b c d := Real.sqrt_pos.2 (by linarith)
  have hRsq : (r a b c d)^2=1-b*c/(a*d) := Real.sq_sqrt (by linarith)
  have hR' : r a b c d≤1 := by
    have hrp := Real.sqrt_nonneg (1-b*c/(a*d))
    by_contra! hbad
    nlinarith [mul_pos (sub_pos.mpr hbad) (show 0<r a b c d+1 by positivity)]
  have hs := normalized (r a b c d) t hR hR' ht ht'
  have hval : eta a b c d (-(b/a)*t) = (b^2/(a*d))*F (r a b c d) t := by
    unfold eta F
    rw [hRsq]
    have hsmall : b*c*t ≤ b*c := by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0≤b*c by positivity)]
    have den : c*(-(b/a)*t)+d≠0 := by
      intro he
      have h := congrArg (fun x : ℝ => a*x) he
      field_simp [ha.ne'] at h
      nlinarith
    have den' : 1-(1-(1-b*c/(a*d)))*t≠0 := by
      intro he
      field_simp [ha.ne',hd.ne'] at he
      nlinarith
    have hden : c*(-(b/a)*t)+d=d*(1-(1-(1-b*c/(a*d)))*t) := by
      field_simp [ha.ne',hd.ne']
      ring
    have hnum : -(a*(-(b/a)*t)^2+b*(-(b/a)*t)) = (b^2/a)*(t*(1-t)) := by
      field_simp [ha.ne']
      ring
    rw [hden,hnum]
    field_simp [ha.ne',hd.ne',den']
    ring
  have hm : (b^2/(a*d))*(1/(1+r a b c d)^2) =
      (b/c)*(1-r a b c d)/(1+r a b c d) := by
    have h := hRsq
    field_simp [ha.ne',hd.ne',hc.ne'] at h
    field_simp [ha.ne',hd.ne',hc.ne',show 1+r a b c d≠0 by positivity]
    linear_combination b*(1+r a b c d)*h
  rw [hval,←hm]
  have hpos : 0<b^2/(a*d) := by positivity
  exact ⟨mul_le_mul_of_nonneg_left hs.1 hpos.le, by
    rw [mul_right_inj' hpos.ne']
    exact hs.2⟩
#print axioms normalized
#print axioms sourceMaximum
end PhysicsBatch02.BrandnerOnsagerEfficiency
