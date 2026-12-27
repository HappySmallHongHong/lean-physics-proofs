import Mathlib.Tactic
/-! Apertet–Ouerdane–Goupil–Lecoeur, J Appl Phys (2014), DOI10.1063/1.4897350,
arXiv:1409.0101 p3 Eq(4),(7)–(9). Constant incoming heat flux (Norton thermal model):
normalized power proportional to m/(m+1+ZT)^2, constant positive prefactor;
constant temperature difference (Thévenin) has m/(m+1)^2.
https://arxiv.org/pdf/1409.0101#page=3 -/
namespace PhysicsBatch02.ApertetNortonLoadOptimum
noncomputable def P (K a m : ℝ) := K*m/(m+a)^2
theorem maximum (K a m : ℝ) (hK : 0<K) (ha : 0<a) (hm : 0≤m) :
    P K a m ≤ K/(4*a) ∧ (P K a m=K/(4*a) ↔ m=a) := by
  have hp : 0<(m+a)^2 := sq_pos_of_pos (by linarith)
  have hq : 0<4*a := by positivity
  unfold P
  refine ⟨(div_le_div_iff₀ hp hq).mpr ?_,?_⟩
  · nlinarith [mul_nonneg hK.le (sq_nonneg (m-a))]
  · constructor
    · intro h
      have h' := (div_eq_div_iff hp.ne' hq.ne').mp h
      have hz : K*(m-a)^2=0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hK.ne'))
    · rintro rfl
      field_simp
      ring
theorem thermalModels (K ZT m : ℝ) (hK : 0<K) (hz : 0<ZT) (hm : 0≤m) :
    P K (1+ZT) m ≤ K/(4*(1+ZT)) ∧
    (P K (1+ZT) m=K/(4*(1+ZT)) ↔ m=1+ZT) ∧
    P K 1 m ≤ K/4 ∧ (P K 1 m=K/4 ↔ m=1) := by
  have h1 := maximum K (1+ZT) m hK (by positivity) hm
  have h2 := maximum K 1 m hK (by norm_num) hm
  norm_num at h2
  exact ⟨h1.1,h1.2,h2.1,h2.2⟩
#print axioms maximum
#print axioms thermalModels
end PhysicsBatch02.ApertetNortonLoadOptimum
