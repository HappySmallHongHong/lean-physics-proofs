import Mathlib.Tactic

/-! Foods 10 (2021) 2630 Eq (11), water mass fraction w in a binary maltodextrin-water glass transition model. Fixed positive empirical coefficient k. https://www.mdpi.com/2304-8158/10/11/2630 -/
namespace PhysicsBatch06.GordonTaylorTransition
noncomputable def denom (k w:ℝ):ℝ := k*w+(1-w)
noncomputable def Tg (k Tw Ts w:ℝ):ℝ := (k*w*Tw+(1-w)*Ts)/denom k w
theorem den_positive (k w:ℝ) (hk:0<k) (hw:0≤w) (hw':w≤1) :
    0<denom k w := by
  unfold denom
  rcases eq_or_lt_of_le hw with h|h
  · rw [← h]; norm_num
  · have hkw:=mul_pos hk h
    linarith
theorem difference (k Tw Ts u v:ℝ) (hu:denom k u≠0) (hv:denom k v≠0) :
    Tg k Tw Ts u-Tg k Tw Ts v=k*(v-u)*(Ts-Tw)/(denom k u*denom k v) := by
  unfold Tg
  field_simp [hu,hv]
  unfold denom
  ring
theorem strict_drying (k Tw Ts u v:ℝ) (hk:0<k) (hT:Tw<Ts)
    (hu:0≤u) (huv:u<v) (hv:v≤1) :
    Tg k Tw Ts v<Tg k Tw Ts u := by
  have hdu := den_positive k u hk hu (by linarith)
  have hdv := den_positive k v hk (by linarith) hv
  have huvp:0<v-u := sub_pos.mpr huv
  have hTp:0<Ts-Tw := sub_pos.mpr hT
  have hp:0<k*(v-u)*(Ts-Tw)/(denom k u*denom k v) := by positivity
  rw [← difference k Tw Ts u v hdu.ne' hdv.ne'] at hp
  linarith
theorem mass_fraction (k Tw Ts w TgObs:ℝ) (hd:denom k w≠0)
    (hne:k*(TgObs-Tw)+(Ts-TgObs)≠0) (obs:TgObs=Tg k Tw Ts w) :
    w=(Ts-TgObs)/(k*(TgObs-Tw)+(Ts-TgObs)) := by
  unfold Tg at obs
  have h:= (eq_div_iff hd).1 obs
  unfold denom at h
  apply (eq_div_iff hne).2
  linarith
#print axioms den_positive
#print axioms difference
#print axioms strict_drying
#print axioms mass_fraction
end PhysicsBatch06.GordonTaylorTransition
