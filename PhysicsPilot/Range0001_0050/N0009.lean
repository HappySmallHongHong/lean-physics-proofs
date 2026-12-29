import Mathlib.Tactic
/-! AAPT 2025 PhysicsBowl Q25, p.6.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=6
Classical equipartition for an ideal diatomic gas in the regime with three
translational and two rotational quadratic modes active (vibrations neglected).
For n moles and R J/(mol K), ΔU=f nR ΔT/2, Δ(PV)=nR ΔT, for f effective
quadratic modes. Cv,Cp total heat capacities in J/K, positive n,R and nonzero
temperature change in K. Derive the ratio from U and H=U+PV, not from
assuming the requested adiabatic index. -/
namespace PhysicsPilot.Range0001_0050.N0009

theorem heat_capacity (f n R dT dU dPV cv cp : ℝ) (hf : 0<f)
    (hn : 0<n) (hR : 0<R) (ht : dT≠0)
    (hu : dU=f*n*R*dT/2) (hpv : dPV=n*R*dT)
    (hv : cv*dT=dU) (hp : cp*dT=dU+dPV) :
    cv=f*n*R/2 ∧ cp=(f+2)*n*R/2 ∧ cp/cv=(f+2)/f := by
  have hv' : cv=f*n*R/2 := by
    have e : (cv-f*n*R/2)*dT=0 := by nlinarith only [hu,hv]
    rcases mul_eq_zero.mp e with hh|hh
    · linarith
    · contradiction
  have hp' : cp=(f+2)*n*R/2 := by
    have e : (cp-(f+2)*n*R/2)*dT=0 := by nlinarith only [hu,hpv,hp]
    rcases mul_eq_zero.mp e with hh|hh
    · linarith
    · contradiction
  refine ⟨hv',hp',?_⟩
  rw [hv',hp']
  have hcv : f*n*R/2 ≠ 0 := ne_of_gt (by positivity)
  field_simp [hcv,ne_of_gt hf]
  ring

theorem diatomic (n R dT dU dPV cv cp : ℝ)
    (hn : 0<n) (hR : 0<R) (ht : dT≠0)
    (hu : dU=5*n*R*dT/2) (hpv : dPV=n*R*dT)
    (hv : cv*dT=dU) (hp : cp*dT=dU+dPV) :
    cp/cv=7/5 := by
  have h := (heat_capacity 5 n R dT dU dPV cv cp (by norm_num) hn hR ht hu hpv hv hp).2.2
  norm_num at h ⊢
  exact h

#print axioms heat_capacity
#print axioms diatomic
end PhysicsPilot.Range0001_0050.N0009
