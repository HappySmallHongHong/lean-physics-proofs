import Mathlib.Tactic
/-! AAPT PhysicsBowl 2026 Q30 p.7. Isolated rotating skater, initial I1 and
omega1, final I2>0; angular momentum conserved, external torque negligible.
Inertia kg m², angular speed rad/s. Derive exact source ratio and energy
increase from rotational work (kinetic energy is not conserved).
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=7 -/
namespace PhysicsPilot.Range0001_0050.N0036
theorem ratio (I J w z : ℝ) (hI : 0<I) (hJ : 0<J) (hJ' : J<I)
    (hw : 0<w) (h : I*w=J*z) :
    z=I*w/J ∧ w<z ∧ I*w^2/2<J*z^2/2 := by
  have hz : z=I*w/J := (eq_div_iff hJ.ne').2 (by linarith)
  have ht : w<z := by
    rw [hz]
    exact (lt_div_iff₀ hJ).2 (by nlinarith [mul_pos (sub_pos.mpr hJ') hw])
  refine ⟨hz,ht,?_⟩
  have hpos : 0<I*w := by positivity
  have hgap := mul_pos hpos (sub_pos.mpr ht)
  have herr : J*z^2=I*w*z := by linear_combination -z*h
  linarith
theorem source (z : ℝ) (h : (5:ℝ)*2=2*z) : z=5 := by linarith
#print axioms ratio
#print axioms source
end PhysicsPilot.Range0001_0050.N0036 
