import Mathlib.Tactic
/-! AAPT 2025 PhysicsBowl Q40 p.10.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=10
Reversible ideal-gas Carnot cycle. Q1 and Q3 denote positive magnitudes
of absorbed and rejected heat in joules (not signed Q3); Q2 and Q4
are zero for adiabatic legs. Heat into gas minus delivered work gives
internal energy change, which vanishes for a full cycle. Efficiency
dimensionless = net work / absorbed heat. Derive source heat-ratio
and optionally reversible-reservoir temperature ratio in kelvin. -/
namespace PhysicsPilot.Range0001_0050.N0011

theorem heat_ratio (Q1 Q2 Q3 Q4 W dU eta : ℝ) (hq1 : 0<Q1) (hq3 : 0<Q3)
    (hq2 : Q2=0) (hq4 : Q4=0) (hcycle : dU=0)
    (hfirst : dU=Q1+Q2-Q3+Q4-W) (heff : eta=W/Q1) :
    W=Q1-Q3 ∧ eta=1-Q3/Q1 ∧ eta<1 := by
  have hw : W=Q1-Q3 := by linarith
  have heta : eta=1-Q3/Q1 := by rw [heff,hw,sub_div,div_self (ne_of_gt hq1)]
  exact ⟨hw,heta,by rw [heta]; have := div_pos hq3 hq1; linarith⟩

theorem reversible_ratio (Qh Qc Th Tc eta : ℝ)
    (hh : 0<Qh) (ht : 0<Th) (hc : 0<Tc) (hlt : Tc<Th)
    (hentropy : Qh/Th=Qc/Tc) (heta : eta=1-Qc/Qh) :
    eta=1-Tc/Th ∧ 0<eta ∧ eta<1 := by
  have H : Qh*Tc=Qc*Th := (div_eq_div_iff (ne_of_gt ht) (ne_of_gt hc)).mp hentropy
  have hratio : Qc/Qh=Tc/Th := (div_eq_div_iff (ne_of_gt hh) (ne_of_gt ht)).mpr (by nlinarith only [H])
  rw [hratio] at heta
  have hpos : 0<Tc/Th := div_pos hc ht
  have hsmall : Tc/Th<1 := (div_lt_one ht).mpr hlt
  exact ⟨heta,by linarith,by linarith⟩

#print axioms heat_ratio
#print axioms reversible_ratio
end PhysicsPilot.Range0001_0050.N0011
