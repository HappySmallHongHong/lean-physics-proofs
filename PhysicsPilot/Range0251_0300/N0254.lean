import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/- Source: https://www.mdpi.com/2227-9717/12/1/9
Processes 12(1)9 Eqs7 and9 generic hindered settling flux definition. Fixed positive exponent n and normalized single-particle velocity. Paper model only, not separator design or operating guidance. -/
open Set
namespace PhysicsPilot.Range0251_0300.N0254
noncomputable def flux (n x : ℝ) := x*(1-x)^n
theorem flux_derivative (n x : ℝ) (hx:x<1) :
    HasDerivAt (flux n) ((1-x)^(n-1)*(1-(n+1)*x)) x := by
  have h0 : 0<1-x := by linarith
  have g : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    simpa using (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  have hd := g.rpow_const (Or.inl h0.ne') (p:=n)
  have hh := (hasDerivAt_id x).mul hd
  convert hh using 1
  have e : (1-x)^n = (1-x)^(n-1)*(1-x) := by
    calc (1-x)^n = (1-x)^((n-1)+1) := by congr 1; ring
         _ = (1-x)^(n-1)*(1-x)^ (1:ℝ) := Real.rpow_add h0 _ _
         _ = _ := by rw [Real.rpow_one]
  simp only [id_eq,one_mul]
  rw [e]; ring
theorem interior_optimum (n : ℝ) (hn:0<n) :
    ∀ x ∈ Ioo (0:ℝ) 1, x≠1/(n+1) → flux n x < flux n (1/(n+1)) := by
  have hd : 0<n+1 := by linarith
  have hstar0 : 0<1/(n+1) := by positivity
  have hstar1 : 1/(n+1)<1 := (div_lt_iff₀ hd).2 (by linarith)
  let c : ℝ := 1/(n+1)
  have hc0:0<c := hstar0
  have hc1:c<1 := hstar1
  have hcprod : (n+1)*c=1 := by dsimp [c]; field_simp
  have fcont : ContinuousOn (flux n) (Ioo (0:ℝ) 1) := by
    intro x hx
    exact (flux_derivative n x hx.2).continuousAt.continuousWithinAt
  intro x hx hne
  by_cases hxc : x<c
  · have hsubset : Icc x c ⊆ Ioo (0:ℝ) 1 := by
      intro y hy; exact ⟨lt_of_lt_of_le hx.1 hy.1,lt_of_le_of_lt hy.2 hc1⟩
    have hmono : StrictMonoOn (flux n) (Icc x c) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc x c) (fcont.mono hsubset)
      rw [interior_Icc]
      intro y hy
      rw [(flux_derivative n y (lt_trans hy.2 hc1)).deriv]
      have hbase:0<(1-y)^(n-1) := Real.rpow_pos_of_pos (by linarith [hy.2,hc1]) _
      have hlin:0<1-(n+1)*y := by nlinarith [mul_pos hd (sub_pos.mpr hy.2)]
      exact mul_pos hbase hlin
    exact hmono ⟨le_rfl,hxc.le⟩ ⟨hxc.le,le_rfl⟩ hxc
  · have hcx:c<x := lt_of_le_of_ne (le_of_not_gt hxc) (Ne.symm hne)
    have hsubset : Icc c x ⊆ Ioo (0:ℝ) 1 := by
      intro y hy; exact ⟨lt_of_lt_of_le hc0 hy.1,lt_of_le_of_lt hy.2 hx.2⟩
    have hanti : StrictAntiOn (flux n) (Icc c x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc c x) (fcont.mono hsubset)
      rw [interior_Icc]
      intro y hy
      rw [(flux_derivative n y (lt_trans hy.2 hx.2)).deriv]
      have hbase:0<(1-y)^(n-1) := Real.rpow_pos_of_pos (by linarith [hy.2,hx.2]) _
      have hlin:1-(n+1)*y<0 := by nlinarith [mul_pos hd (sub_pos.mpr hy.1)]
      exact mul_neg_of_pos_of_neg hbase hlin
    exact hanti ⟨le_rfl,hcx.le⟩ ⟨hcx.le,le_rfl⟩ hcx
#print axioms flux_derivative
#print axioms interior_optimum
end PhysicsPilot.Range0251_0300.N0254
