import Mathlib.Tactic
/-! AAPT PhysicsBowl 2026 Q41 p.9. Thin convex lens idealized paraxial imaging,
fixed positive object-screen distance L, positive distinct lens positions
x,y strictly between object and screen. Lens relation f L=x(L−x).
Derives conjugate positions, f, and exact source 20 cm and 30 cm.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=9 -/
namespace PhysicsPilot.Range0001_0050.N0038
theorem conjugate (L f x y : ℝ) (hL : 0<L) (hxy : x≠y)
    (hx : f*L=x*(L-x)) (hy : f*L=y*(L-y)) :
    L=x+y ∧ f=x*y/(x+y) := by
  have hf : (x-y)*(L-x-y)=0 := by linear_combination hy-hx
  have hsum : L=x+y := by
    have h := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hxy)
    linarith
  refine ⟨hsum,?_⟩
  apply (eq_div_iff (show x+y≠0 by linarith)).2
  rw [←hsum]
  rw [hx]
  nlinarith
theorem source (L f : ℝ) (hL : 0<L)
    (h1 : f*L=20*(L-20)) (h2 : f*L=30*(L-30)) :
    L=50 ∧ f=12 := by
  have h := conjugate L f 20 30 hL (by norm_num) h1 h2
  norm_num at h
  exact h
#print axioms conjugate
#print axioms source
end PhysicsPilot.Range0001_0050.N0038
