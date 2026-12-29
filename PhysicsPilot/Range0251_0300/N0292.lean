import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/- Source: https://pmc.ncbi.nlm.nih.gov/articles/PMC8142700/pdf/#page=10
The color appearance of curved transparent objects, J Vision 2021,
Color space conversion p10, CIELAB piecewise auxiliary f(t), δ=6/29. Exact branch identities
and derivative equality at their meeting point; ordinary color science. -/
namespace PhysicsPilot.Range0251_0300.N0292
noncomputable def delta : ℝ := 6/29
noncomputable def low (t : ℝ) := t/(3*delta^2)+4/29
noncomputable def high (t : ℝ) := t^(1/3:ℝ)
theorem high_at_join : high (delta^3)=delta := by
  unfold high
  rw [← Real.rpow_natCast delta 3,← Real.rpow_mul (by norm_num [delta] : 0≤delta)]
  norm_num
theorem low_at_join : low (delta^3)=delta := by norm_num [low,delta]
theorem low_slope : HasDerivAt low (1/(3*delta^2)) (delta^3) := by
  unfold low
  convert (((hasDerivAt_id (delta^3)).div_const (3*delta^2)).add_const (4/29)) using 1

theorem high_slope : HasDerivAt high (1/(3*delta^2)) (delta^3) := by
  unfold high
  have h:0<delta^3:=by norm_num [delta]
  have hd := (hasDerivAt_id (delta^3)).rpow_const (Or.inl h.ne') (p:=1/3)
  convert hd using 1
  simp only [id_eq,mul_one]
  rw [← Real.rpow_natCast delta 3,← Real.rpow_mul (by norm_num [delta] : 0≤delta)]
  rw [show ((3:ℕ):ℝ)*(1/3-1)= -2 by norm_num,Real.rpow_neg (by norm_num [delta] : 0≤delta)]
  norm_num [delta, Real.rpow_natCast]
#print axioms high_at_join
#print axioms low_at_join
#print axioms low_slope
#print axioms high_slope
end PhysicsPilot.Range0251_0300.N0292
