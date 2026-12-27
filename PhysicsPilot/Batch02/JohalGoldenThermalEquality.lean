import Mathlib.Tactic
/-! Johal, Eur J Phys 41 065101 (2020), two-bath thermal machine equal-efficiency condition
E=1-zθ, R=θ/(z'−θ), z,z'≥1. Eqs (10)–(12) p5, θ is absolute temperature ratio,
z and z' dimensionless irreversibility parameters.
https://arxiv.org/pdf/2006.04745#page=5 -/
namespace PhysicsBatch02.JohalGoldenThermalEquality
noncomputable def eff (p : ℝ) : ℝ := (Real.sqrt (p^2+4)-p)/2
noncomputable def golden (p : ℝ) : ℝ := (Real.sqrt (p^2+4)+p)/2
theorem effProperties (p : ℝ) (hp : 1≤p) :
    0<eff p ∧ eff p<1 ∧ (eff p)^2+p*eff p=1 ∧ eff p=1/golden p := by
  have hsq := Real.sq_sqrt (show 0≤p^2+4 by positivity)
  have hs := Real.sqrt_nonneg (p^2+4)
  have hgt : p<Real.sqrt (p^2+4) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤p+Real.sqrt (p^2+4) by linarith)]
  have hlt : Real.sqrt (p^2+4)<p+2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤Real.sqrt (p^2+4)+p+2 by linarith)]
  have hpos : 0<golden p := by unfold golden; linarith
  unfold eff
  refine ⟨by linarith,by linarith,by nlinarith,?_⟩
  apply (eq_div_iff hpos.ne').2
  unfold golden
  nlinarith

theorem exactMatch (z w θ : ℝ) (hz : 1≤z) (hw : 1≤w) (ht : 0<θ) (ht' : θ<1) :
    1-z*θ=θ/(w-θ) ↔ θ=(1-eff (z*w))/z := by
  have hp : 1≤z*w := by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hw)]
  have ze : 0<z := by linarith
  have de : 0<w-θ := by linarith
  have ⟨he,hel,heq,_⟩ := effProperties (z*w) hp
  constructor
  · intro h
    have ha := (eq_div_iff de.ne').mp h
    let E := 1-z*θ
    have hE : 0<E := by dsimp [E]; rw [h]; positivity
    have hp1 : E^2+z*w*E=1 := by dsimp [E]; nlinarith [congrArg (fun x : ℝ => z*x) ha]
    have hf : (E-eff (z*w))*(E+eff (z*w)+z*w)=0 := by nlinarith
    have hs : 0<E+eff (z*w)+z*w := by positivity
    have hfinal := (mul_eq_zero.mp hf).resolve_right hs.ne'
    apply (eq_div_iff ze.ne').2
    dsimp [E] at hfinal
    linarith
  · intro ht0
    have ht1 := (eq_div_iff ze.ne').mp ht0
    apply (eq_div_iff de.ne').2
    have hE : 1-z*θ=eff (z*w) := by linarith [mul_comm θ z]
    rw [hE]
    have hf : z*(eff (z*w)*(w-θ))=z*θ := by
      nlinarith [congrArg (fun x : ℝ => eff (z*w)*x) ht1,mul_comm θ z]
    exact mul_left_cancel₀ ze.ne' hf

theorem attained (z w : ℝ) (hz : 1≤z) (hw : 1≤w) :
    ∃ θ : ℝ, 0<θ ∧ θ<1 ∧ 1-z*θ=θ/(w-θ) ∧ 1-z*θ=1/golden (z*w) := by
  have hp : 1≤z*w := by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hw)]
  have ze : 0<z := by linarith
  have ⟨he,hel,_,hgold⟩ := effProperties (z*w) hp
  let θ := (1-eff (z*w))/z
  have ht : 0<θ := by dsimp [θ]; exact div_pos (by linarith) ze
  have ht' : θ<1 := by dsimp [θ]; rw [div_lt_one ze]; linarith
  refine ⟨θ,ht,ht',(exactMatch z w θ hz hw ht ht').mpr rfl,?_⟩
  rw [←hgold]
  dsimp [θ]
  field_simp
#print axioms effProperties
#print axioms exactMatch
#print axioms attained
end PhysicsBatch02.JohalGoldenThermalEquality
