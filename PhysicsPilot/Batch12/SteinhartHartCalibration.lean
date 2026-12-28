import Mathlib.Tactic
/-! Electronics 12 (2023) 2188 Eq2, 1/T=A+B lnR+C(lnR)^3.
Three increasing positive log-resistance readings identify coefficients.
x,y,z are known natural-log ohmic readings; same reciprocal temperatures. -/
namespace PhysicsBatch12.SteinhartHartCalibration
theorem unique_three (x y z A B C A' B' C' : ℝ)
    (hx:0<x) (hxy:x<y) (hyz:y<z)
    (h1:A+B*x+C*x^3=A'+B'*x+C'*x^3)
    (h2:A+B*y+C*y^3=A'+B'*y+C'*y^3)
    (h3:A+B*z+C*z^3=A'+B'*z+C'*z^3) :
    A=A' ∧ B=B' ∧ C=C' := by
  have p : (y-x)*((B-B')+(C-C')*(x^2+x*y+y^2))=0 := by nlinarith
  have q : (z-y)*((B-B')+(C-C')*(y^2+y*z+z^2))=0 := by nlinarith
  have p' := (mul_eq_zero.mp p).resolve_left (by linarith)
  have q' := (mul_eq_zero.mp q).resolve_left (by linarith)
  have r : (C-C')*((z-x)*(x+y+z))=0 := by nlinarith
  have hr := (mul_eq_zero.mp r).resolve_right (ne_of_gt (mul_pos (by linarith) (by linarith)))
  have hcc : C=C' := by linarith
  subst C'
  have hbb : B=B' := by linarith
  subst B'
  exact ⟨by linarith,rfl,rfl⟩
#print axioms unique_three
end PhysicsBatch12.SteinhartHartCalibration
