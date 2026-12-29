import Mathlib.Tactic
/-! AAPT PhysicsBowl 2024 Q48, p.11. Ideal identical spherical conducting liquid drops
merge without evaporation, volume conserved, initial radius1 mm, charge2e−15 C
conserved (second drop uncharged), ideal electrostatic surface potential V=kQ/R,
k=9e9 N m²/C². No real material/experimental claims.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=11 -/
namespace PhysicsPilot.Range0051_0100.N0053
theorem answer (R V:ℝ) (hR:0<R) (hvol:R^3=2*(1/1000:ℝ)^3)
    (hV:V*R=9*10^9*(2/10^15)) :
    0.001259<R ∧ R<0.001260 ∧ 0.01425<V ∧ V<0.01435 := by
  have hRlo:0.001259<R := by
    by_contra! hh
    have hh' : R^3≤(0.001259:ℝ)^3 := pow_le_pow_left₀ hR.le hh 3
    linarith
  have hRhi:R<0.001260 := by
    by_contra! hh
    have hh' : (0.001260:ℝ)^3≤R^3 := pow_le_pow_left₀ (by norm_num) hh 3
    linarith
  have he:V=(0.000018:ℝ)/R := by
    apply (eq_div_iff hR.ne').2
    norm_num at hV ⊢
    exact hV
  refine ⟨hRlo,hRhi,?_,?_⟩
  · rw [he]; exact (lt_div_iff₀ hR).2 (by linarith)
  · rw [he]; exact (div_lt_iff₀ hR).2 (by linarith)
#print axioms answer
end PhysicsPilot.Range0051_0100.N0053
