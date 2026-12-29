import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Design optimization of cross-counter flow compact heat exchanger for
energy recovery ventilator, Int. J. Air-Conditioning and Refrigeration
(2022), Eqs.(10)–(13), DOI: 10.1007/s44189-022-00016-2.
https://link.springer.com/article/10.1007/s44189-022-00016-2
For the equal heat-capacity case C_r=1 the source uses empirical unmixed
crossflow effectiveness and exact counterflow ε=N/(1+N). Establish their
physical bounds, counterflow outlet ordering and threshold, with distinct
positive temperature difference and dimensionless N=NTU>0.
-/
namespace PhysicsPilot.Range0051_0100.N0057

noncomputable def cross (N : ℝ) :=
  1-Real.exp (N^((22:ℝ)/100)*(Real.exp (-N^((78:ℝ)/100))-1))
noncomputable def counter (N : ℝ) := N/(1+N)
noncomputable def hotOut (N Th Tc : ℝ) := Th-counter N*(Th-Tc)
noncomputable def coldOut (N Th Tc : ℝ) := Tc+counter N*(Th-Tc)

theorem cross_bounds (N : ℝ) (hN : 0<N) : 0<cross N ∧ cross N<1 := by
  have h1 : 0<N^((22:ℝ)/100) := Real.rpow_pos_of_pos hN _
  have h2 : 0<N^((78:ℝ)/100) := Real.rpow_pos_of_pos hN _
  have h3 : Real.exp (-N^((78:ℝ)/100))<1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold cross
  constructor
  · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg h1 (sub_neg.mpr h3)))
  · linarith [Real.exp_pos (N^((22:ℝ)/100)*(Real.exp (-N^((78:ℝ)/100))-1))]

theorem cross_strict_increase (N₁ N₂ : ℝ) (h1 : 0<N₁) (h12 : N₁<N₂) :
    cross N₁<cross N₂ := by
  have h2 : 0<N₂ := lt_trans h1 h12
  have ha := Real.rpow_lt_rpow h1.le h12 (by norm_num : 0<(22:ℝ)/100)
  have hb := Real.rpow_lt_rpow h1.le h12 (by norm_num : 0<(78:ℝ)/100)
  have hpa : 0<N₁^((22:ℝ)/100) := by positivity
  have hpb : 0<N₂^((22:ℝ)/100) := by positivity
  have hpc : 0<N₁^((78:ℝ)/100) := by positivity
  have he₁ : Real.exp (-N₁^((78:ℝ)/100))<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he₂ : Real.exp (-N₂^((78:ℝ)/100))<Real.exp (-N₁^((78:ℝ)/100)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hm : N₁^((22:ℝ)/100)*(1-Real.exp (-N₁^((78:ℝ)/100))) <
      N₂^((22:ℝ)/100)*(1-Real.exp (-N₂^((78:ℝ)/100))) :=
    mul_lt_mul ha (by linarith) (by linarith) hpb.le
  unfold cross
  have harg : N₂^((22:ℝ)/100)*(Real.exp (-N₂^((78:ℝ)/100))-1) <
      N₁^((22:ℝ)/100)*(Real.exp (-N₁^((78:ℝ)/100))-1) := by linarith
  linarith [Real.exp_lt_exp.mpr harg]

theorem counter_bounds (N : ℝ) (hN : 0<N) : 0<counter N ∧ counter N<1 := by
  unfold counter
  have h : 0<1+N := by linarith
  exact ⟨div_pos hN h,(div_lt_one h).mpr (by linarith)⟩

theorem outlet_gap (N Th Tc : ℝ) (hN : 0<N) :
    hotOut N Th Tc-coldOut N Th Tc =
      (1-N)/(1+N)*(Th-Tc) := by
  unfold hotOut coldOut counter
  field_simp [show 1+N≠0 by linarith]; ring

theorem outlet_crossing (N Th Tc : ℝ) (hN : 0<N) (ht : Tc<Th) :
    hotOut N Th Tc<coldOut N Th Tc ↔ 1<N := by
  rw [← sub_neg, outlet_gap N Th Tc hN]
  have hpos : 0<Th-Tc := sub_pos.mpr ht
  have hden : 0<1+N := by linarith
  constructor
  · intro H
    by_contra! hn
    have Hn : 0≤(1-N)/(1+N) := div_nonneg (by linarith) hden.le
    exact (not_lt_of_ge (mul_nonneg Hn hpos.le)) H
  · intro H
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hden) hpos

#print axioms cross_bounds
#print axioms cross_strict_increase
#print axioms counter_bounds
#print axioms outlet_gap
#print axioms outlet_crossing
end PhysicsPilot.Range0051_0100.N0057
