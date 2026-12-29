import Mathlib.Tactic
/- Source: https://advanced.onlinelibrary.wiley.com/doi/full/10.1002/adma.202210807
Raman frequency pair ν0±νv, original spectral comparison study J Raman
Spectroscopy https://analyticalsciencejournals.onlinelibrary.wiley.com/doi/10.1002/jrs.5523 and Adv Materials 10.1002/adma.202210807
Table1 wavelength shifts. Normalize x=λ0 Δwavenumber in (0,1).
No spectroscopy apparatus, intensity or procedures; pure spectral algebra. -/
namespace PhysicsPilot.Range0301_0350.N0302
noncomputable def stokes (l x : ℝ) := l/(1-x)
noncomputable def antistokes (l x : ℝ) := l/(1+x)
theorem reciprocal_symmetry (l x : ℝ) (hl:0<l) (hx:0<x) (h1:x<1) :
    1/stokes l x+1/antistokes l x=2/l := by
  have hm:1-x≠0:=by linarith
  have hp:1+x≠0:=by linarith
  unfold stokes antistokes
  field_simp [hl.ne',hm,hp]
  ring
theorem wavelength_asymmetry (l x : ℝ) (hl:0<l) (hx:0<x) (h1:x<1) :
    antistokes l x<l ∧ l<stokes l x ∧
    stokes l x-l > l-antistokes l x := by
  have hminus:0<1-x:=by linarith
  have hplus:0<1+x:=by linarith
  unfold stokes antistokes
  have yes: l/(1-x)-l=l*x/(1-x):=by field_simp [hminus.ne'];ring
  have no: l-l/(1+x)=l*x/(1+x):=by field_simp [hplus.ne'];ring
  have hdiff:=div_lt_div_of_pos_left (mul_pos hl hx) hminus (by linarith : 1-x<1+x)
  refine ⟨(div_lt_iff₀ hplus).2 ?_,(lt_div_iff₀ hminus).2 ?_,?_⟩
  · nlinarith
  · nlinarith
  · simpa only [yes,no] using hdiff
#print axioms reciprocal_symmetry
#print axioms wavelength_asymmetry
end PhysicsPilot.Range0301_0350.N0302
