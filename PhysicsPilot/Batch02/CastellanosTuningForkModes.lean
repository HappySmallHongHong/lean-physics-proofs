import Mathlib.Tactic
/-! Castellanos-Gomez et al, Nanotechnology 20 215502 (2009), arXiv:1003.2607 p4 Eq(4).
Two coupled linear oscillators representing unequal tuning fork prongs. m1,m2 are positive
masses (kg), s1,s2 total individual linear stiffnesses (N/m), k positive coupling stiffness.
The harmonic ansatz has squared angular frequency lam (s⁻²); nonzero amplitudes (u,v).
We derive the exact characteristic roots, covering the printed unequal-prong equations
without claiming the source's small-perturbation approximation as exact.
https://arxiv.org/pdf/1003.2607#page=4 -/
namespace PhysicsBatch02.CastellanosTuningForkModes
def Mode (m1 m2 s1 s2 k lam : ℝ) : Prop :=
  ∃ u v : ℝ, (u≠0 ∨ v≠0) ∧ (s1-m1*lam)*u=k*v ∧ (s2-m2*lam)*v=k*u
noncomputable def disc (m1 m2 s1 s2 k : ℝ) :=
  Real.sqrt ((s1/m1-s2/m2)^2+4*k^2/(m1*m2))
theorem detIff (m1 m2 s1 s2 k lam : ℝ) (hk : 0<k) :
    Mode m1 m2 s1 s2 k lam ↔ (s1-m1*lam)*(s2-m2*lam)=k^2 := by
  constructor
  · rintro ⟨u,v,huv,h1,h2⟩
    have hu : u≠0 := by
      intro h
      rw [h,mul_zero] at h1
      have hv : v=0 := (mul_eq_zero.mp h1.symm).resolve_left hk.ne'
      rcases huv with q|q <;> contradiction
    have h : ((s1-m1*lam)*(s2-m2*lam)-k^2)*u=0 := by
      linear_combination (s2-m2*lam)*h1+k*h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hu)
  · intro h
    refine ⟨k,s1-m1*lam,Or.inl hk.ne',by ring,?_⟩
    nlinarith
theorem roots (m1 m2 s1 s2 k lam : ℝ) (hm1 : 0<m1) (hm2 : 0<m2) (hk : 0<k) :
    Mode m1 m2 s1 s2 k lam ↔
    lam=(s1/m1+s2/m2+disc m1 m2 s1 s2 k)/2 ∨
    lam=(s1/m1+s2/m2-disc m1 m2 s1 s2 k)/2 := by
  rw [detIff m1 m2 s1 s2 k lam hk]
  have hm : 0<m1*m2 := mul_pos hm1 hm2
  have hd0 : 0≤(s1/m1-s2/m2)^2+4*k^2/(m1*m2) := by positivity
  have hd : (disc m1 m2 s1 s2 k)^2=(s1/m1-s2/m2)^2+4*k^2/(m1*m2) := Real.sq_sqrt hd0
  have hnorm : (s1-m1*lam)*(s2-m2*lam)=k^2 ↔
      (s1/m1-lam)*(s2/m2-lam)=k^2/(m1*m2) := by
    constructor <;> intro h <;> field_simp [hm1.ne',hm2.ne'] at h ⊢ <;> nlinarith
  rw [hnorm]
  constructor
  · intro h
    have hs : (2*lam-(s1/m1+s2/m2))^2=(disc m1 m2 s1 s2 k)^2 := by
      linear_combination 4*h-hd
    have hf : (2*lam-(s1/m1+s2/m2)-disc m1 m2 s1 s2 k)*
        (2*lam-(s1/m1+s2/m2)+disc m1 m2 s1 s2 k)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with h|h
    · left; linarith
    · right; linarith
  · rintro (h|h) <;> rw [h] <;> linear_combination hd/4
#print axioms detIff
#print axioms roots
end PhysicsBatch02.CastellanosTuningForkModes
