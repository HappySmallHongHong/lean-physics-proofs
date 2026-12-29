import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Abstract modified FRET estimates of the 2012 source Eqs28–30, no physical measurement or manipulation instructions. -/
-- Primary source: https://www.mdpi.com/1422-0067/13/11/15227
namespace PhysicsPilot.Range0351_0400.N0357
noncomputable section

def den (g q e p : ℝ) := g*q*e+(g*p+1-p)*(1-e)
def estimate (g q e p : ℝ) := g*q*e/den g q e p
def life (g q e p : ℝ) := (g*q*e+(g-1)*p*(1-e))/den g q e p
theorem den_pos (g q e p : ℝ) (hg : 0<g) (hq : 0<q) (he : 0<e) (he1 : e<1)
 (hp : 0≤p) (hp1 : p≤1) : 0<den g q e p := by
  have h1 : 0<g*q*e := by positivity
  have h2 : 0≤g*p+1-p := by nlinarith [mul_nonneg (le_of_lt hg) hp]
  unfold den
  exact add_pos_of_pos_of_nonneg h1 (mul_nonneg h2 (by linarith))
theorem donor_vs_acceptor (g q e pd pa : ℝ) (hg : 1<g) (hq : 0<q) (he : 0<e) (he1 : e<1)
 (hd : 0≤pd) (hda : pd<pa) (ha : pa≤1) : estimate g q e pa<estimate g q e pd := by
  have hg0 : 0<g := by linarith
  have hd1 : pd≤1 := by linarith
  have ha0 : 0≤pa := by linarith
  have hp := den_pos g q e pd hg0 hq he he1 hd hd1
  have hq' := den_pos g q e pa hg0 hq he he1 ha0 ha
  have hprod : 0<(g-1)*(pa-pd)*(1-e) := mul_pos (mul_pos (sub_pos.mpr hg) (sub_pos.mpr hda)) (sub_pos.mpr he1)
  have hden : den g q e pd<den g q e pa := by unfold den; nlinarith only [hprod]
  unfold estimate
  exact div_lt_div_of_pos_left (by positivity) hp hden
theorem lifetime_bias (g q e p : ℝ) :
  life g q e p-estimate g q e p=(g-1)*p*(1-e)/den g q e p := by
  unfold life estimate
  rw [add_div]
  ring
theorem positive_bias (g q e p : ℝ) (hg : 1<g) (hq : 0<q) (he : 0<e) (he1 : e<1) (hp : 0<p) (hp1 : p≤1) :
  estimate g q e p<life g q e p := by
  have hh := den_pos g q e p (by linarith) hq he he1 (le_of_lt hp) hp1
  have hp' : 0<(g-1)*p*(1-e)/den g q e p := div_pos (mul_pos (mul_pos (sub_pos.mpr hg) hp) (sub_pos.mpr he1)) hh
  rw [←lifetime_bias] at hp'
  linarith

end
#print axioms den_pos
#print axioms donor_vs_acceptor
#print axioms lifetime_bias
#print axioms positive_bias
end PhysicsPilot.Range0351_0400.N0357
