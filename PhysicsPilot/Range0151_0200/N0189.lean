import Mathlib.Tactic
/-! AAPT 2016 Q34 p8, momentum-magnitude graph 8,2→5,5 kg m/s.
Assume an isolated collinear collision, no reversal (graph does not touch
zero), non-interpenetrating bodies after contact. Orient motion rightward.
The post-collision separation condition gives mass order; additionally,
nonnegative kinetic-energy loss bounds the mass ratio. -/
namespace PhysicsPilot.Range0151_0200.N0189
theorem mass_bounds (m1 m2 : ℝ) (h1 : 0<m1) (h2 : 0<m2)
    (hsep : 5/m1≤5/m2)
    (hpassive : (25:ℝ)/(2*m1)+25/(2*m2)≤64/(2*m1)+4/(2*m2)) :
    m2≤m1 ∧ 7*m1≤13*m2 := by
  have hs := (div_le_div_iff₀ h1 h2).1 hsep
  constructor
  · linarith
  · have h : 0≤39/(2*m1)-21/(2*m2) := by
      rw [show 39/(2*m1)-21/(2*m2)=(64/(2*m1)+4/(2*m2))-(25/(2*m1)+25/(2*m2)) by ring]
      exact sub_nonneg.mpr hpassive
    have hden : 0<4*m1*m2 := by positivity
    have hmul := mul_nonneg h hden.le
    have he : (39/(2*m1)-21/(2*m2))*(4*m1*m2)=78*m2-42*m1 := by
      field_simp [h1.ne',h2.ne']; ring
    rw [he] at hmul;linarith
theorem not_sticking_witness :
    ∃ m1 m2 : ℝ, 0<m1 ∧ 0<m2 ∧ 5/m1<5/m2 ∧
      (25:ℝ)/(2*m1)+25/(2*m2)<64/(2*m1)+4/(2*m2) := by
  exact ⟨2,3/2,by norm_num⟩
theorem same_direction (s1 s2 : ℝ) (h : 8*s1+2*s2=5*s1+5*s2) : s1=s2 := by linarith
#print axioms same_direction
#print axioms mass_bounds
#print axioms not_sticking_witness
end PhysicsPilot.Range0151_0200.N0189
