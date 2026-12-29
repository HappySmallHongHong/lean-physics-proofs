import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2013.pdf#page=8
AAPT PhysicsBowl 2013 Q32 p8, official p3–4. Graph shows two five-second periods, positive/negative half periods, equal signed area zero each cycle. We explicitly assume the graph's sign and area facts, not a particular sinusoid. d'=v and v'=a. -/
open Set
namespace PhysicsPilot.Range0201_0250.N0248
theorem positive_half (v a : ℝ → ℝ) (l m r : ℝ)
    (hlm:l<m) (hmr:m<r)
    (hc : ContinuousOn v (Icc l r))
    (hd : ∀ x ∈ Ioo l r, HasDerivAt v (a x) x)
    (hp : ∀ x ∈ Ioo l m, 0<a x) (hn : ∀ x ∈ Ioo m r, a x<0)
    (hvL:v l=0) (hvR:v r=0) :
    ∀ x ∈ Ioo l r, 0<v x := by
  have hinc : StrictMonoOn v (Icc l m) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l m)
    · exact hc.mono (Icc_subset_Icc_right hmr.le)
    · rw [interior_Icc]
      intro x hx
      rw [(hd x ⟨hx.1,lt_trans hx.2 hmr⟩).deriv]
      exact hp x hx
  have hdec : StrictAntiOn v (Icc m r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc m r)
    · exact hc.mono (Icc_subset_Icc_left hlm.le)
    · rw [interior_Icc]
      intro x hx
      rw [(hd x ⟨lt_trans hlm hx.1,hx.2⟩).deriv]
      exact hn x hx
  intro x hx
  by_cases hxm : x≤m
  · have h := hinc ⟨le_rfl,hlm.le⟩ ⟨hx.1.le,hxm⟩ hx.1
    simpa [hvL] using h
  · have h := hdec ⟨(le_of_lt (lt_of_not_ge hxm)),hx.2.le⟩ ⟨hmr.le,le_rfl⟩ hx.2
    simpa [hvR] using h
theorem last_maximum (a v d : ℝ → ℝ)
    (h0 : v 0=0)
    (hv : ∀ x ∈ Icc (0:ℝ) 10, HasDerivAt v (a x) x)
    (hd : ∀ x ∈ Icc (0:ℝ) 10, HasDerivAt d (v x) x)
    (ha1 : IntervalIntegrable a MeasureTheory.volume 0 5)
    (ha2 : IntervalIntegrable a MeasureTheory.volume 5 10)
    (area1 : ∫ t in (0:ℝ)..5, a t = 0)
    (area2 : ∫ t in (5:ℝ)..10, a t = 0)
    (p1 : ∀ t ∈ Ioo (0:ℝ) (5/2), 0<a t)
    (n1 : ∀ t ∈ Ioo (5/2:ℝ) 5, a t<0)
    (p2 : ∀ t ∈ Ioo (5:ℝ) (15/2), 0<a t)
    (n2 : ∀ t ∈ Ioo (15/2:ℝ) 10, a t<0) :
    ∀ t ∈ Ico (0:ℝ) 10, d t < d 10 := by
  have vc : ContinuousOn v (Icc (0:ℝ) 10) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have dc : ContinuousOn d (Icc (0:ℝ) 10) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=v) (f':=a)
    (a:=0) (b:=5) (by intro t ht; rw [uIcc_of_le (by norm_num : (0:ℝ)≤5)] at ht; exact hv t ⟨ht.1,by linarith [ht.2]⟩) ha1
  have e2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=v) (f':=a)
    (a:=5) (b:=10) (by intro t ht; rw [uIcc_of_le (by norm_num : (5:ℝ)≤10)] at ht; exact hv t ⟨by linarith [ht.1],ht.2⟩) ha2
  have v5 : v 5=0 := by rw [area1,h0] at e1; linarith
  have v10 : v 10=0 := by rw [area2,v5] at e2; linarith
  have one : ∀ t ∈ Ioo (0:ℝ) 5, 0<v t :=
    positive_half v a 0 (5/2) 5 (by norm_num) (by norm_num)
    (vc.mono (Icc_subset_Icc_right (by norm_num))) (by intro t ht; exact hv t ⟨ht.1.le,by linarith [ht.2]⟩) p1 n1 h0 v5
  have two : ∀ t ∈ Ioo (5:ℝ) 10, 0<v t :=
    positive_half v a 5 (15/2) 10 (by norm_num) (by norm_num)
      (vc.mono (Icc_subset_Icc_left (by norm_num))) (by intro t ht; exact hv t ⟨by linarith [ht.1],ht.2.le⟩) p2 n2 v5 v10
  have d1 : StrictMonoOn d (Icc (0:ℝ) 5) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 5) (dc.mono (Icc_subset_Icc_right (by norm_num)))
    rw [interior_Icc]
    intro t ht
    rw [(hd t ⟨ht.1.le,by linarith [ht.2]⟩).deriv]
    exact one t ht
  have d2 : StrictMonoOn d (Icc (5:ℝ) 10) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 5 10) (dc.mono (Icc_subset_Icc_left (by norm_num)))
    rw [interior_Icc]
    intro t ht
    rw [(hd t ⟨by linarith [ht.1],ht.2.le⟩).deriv]
    exact two t ht
  intro t ht
  by_cases ht5:t<5
  · have h15 := d1 ⟨ht.1,ht5.le⟩ ⟨by norm_num,le_rfl⟩ ht5
    have h510 := d2 ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩ (by norm_num : (5:ℝ)<10)
    exact lt_trans h15 h510
  · exact d2 ⟨le_of_not_gt ht5,ht.2.le⟩ ⟨by norm_num,le_rfl⟩ ht.2
#print axioms positive_half
#print axioms last_maximum
end PhysicsPilot.Range0201_0250.N0248
