import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! Sustainability13(19)10585 Eqs2,3. Kasten–Young optical air mass
pressure correction at fixed solar elevation alpha in degrees (sine
uses radians), positive pressures and optical thickness. Spectral
transmission pressure-log difference, not atmospheric validation. -/
namespace PhysicsBatch11.KastenYoungPressureOptics
noncomputable def denominator (a : ℝ) :=
  Real.sin (a*Real.pi/180)+0.50572*Real.rpow (6.07995+a) (-1.6364)
noncomputable def mass (a p p0 : ℝ) := (1/denominator a)*(p/p0)
noncomputable def trans (a p p0 tau : ℝ) := Real.exp (-mass a p p0*tau)
theorem pressure_pair (a p q p0 tau : ℝ) (ha : 0≤a) (ha90 : a≤90)
    (hp : 0<p) (hpq : p<q) (h0 : 0<p0) (ht : 0<tau) :
    0<denominator a ∧ 0<mass a p p0 ∧ mass a p p0<mass a q p0 ∧
    0<trans a q p0 tau ∧ trans a q p0 tau<trans a p p0 tau ∧
    Real.log (trans a p p0 tau / trans a q p0 tau)=(q-p)*tau/(p0*denominator a) := by
  have hsin : 0≤Real.sin (a*Real.pi/180) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have hpip := Real.pi_pos
      nlinarith
  have hr : 0<Real.rpow (6.07995+a) (-1.6364) := Real.rpow_pos_of_pos (by linarith) _
  have hd : 0<denominator a := by unfold denominator; positivity
  have hm : 0<mass a p p0 := by unfold mass; positivity
  have hmq : mass a p p0<mass a q p0 := by
    unfold mass
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hpq h0) (by positivity)
  refine ⟨hd,hm,hmq,Real.exp_pos _,?_,?_⟩
  · unfold trans; apply Real.exp_lt_exp.mpr
    nlinarith [mul_lt_mul_of_pos_right hmq ht]
  · unfold trans
    rw [←Real.exp_sub,Real.log_exp]
    unfold mass; field_simp [h0.ne',hd.ne']; ring
#print axioms pressure_pair
end PhysicsBatch11.KastenYoungPressureOptics
