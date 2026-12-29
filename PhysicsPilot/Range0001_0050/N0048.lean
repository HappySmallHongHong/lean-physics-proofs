import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic
/-! AAPT PhysicsBowl 2024 Q22, exam p.6. Civilian cyclist ideal climbing model:
80 kg, g=10, climb120 m on 6° hill. Each pedal revolution advances 4.9 m;
pedal diameter0.34 m. Ignore friction/other losses as stated.
Conditional geometric and work balance assumptions, not actual bicycle performance.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=6 -/
namespace PhysicsPilot.Range0001_0050.N0048
theorem force (L F:ℝ) (_hL:0<L)
    (hgeom:L*Real.sin (Real.pi/30)=120)
    (hwork:F*(Real.pi*(34/100))*(L/(49/10))=96000) :
    F=(196000/17)*Real.sin (Real.pi/30)/Real.pi ∧ 380<F ∧ F<385 := by
  have hp : 0<Real.pi := Real.pi_pos
  have hw : F*Real.pi*L=96000*(49/10)/(34/100) := by linarith
  have hw' := congrArg (fun x:ℝ=>x*Real.sin (Real.pi/30)) hw
  have hg' := congrArg (fun x:ℝ=>F*Real.pi*x) hgeom
  have hF : F*Real.pi=(196000/17)*Real.sin (Real.pi/30) := by nlinarith [hw',hg']
  have hF' : F=(196000/17)*Real.sin (Real.pi/30)/Real.pi := (eq_div_iff hp.ne').2 hF
  have hx:0<Real.pi/30 := by positivity
  have hxsmall:Real.pi/30≤1 := by linarith [Real.pi_lt_four]
  have hsinpos : 0<Real.sin (Real.pi/30) := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hu := Real.abs_sin_lt_abs (show Real.pi/30≠0 by positivity)
  rw [abs_of_pos hsinpos,abs_of_pos hx] at hu
  have hl := Real.sin_gt_sub_cube hx hxsmall
  have hsquare : (Real.pi/30)^2≤(1/5:ℝ)^2 := pow_le_pow_left₀ hx.le (by linarith [Real.pi_lt_four]) 2
  have he : (99/100:ℝ)*(Real.pi/30)<Real.sin (Real.pi/30) := by
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hsquare)]
  refine ⟨hF',?_,?_⟩
  · rw [hF']; apply (lt_div_iff₀ hp).2; linarith
  · rw [hF']; apply (div_lt_iff₀ hp).2; linarith
#print axioms force
end PhysicsPilot.Range0001_0050.N0048
