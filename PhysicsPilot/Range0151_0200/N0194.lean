import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! AAPT 2016 Q50 p11. Uniform rod pivot L/3 from one end, center offset L/6.
Ideal parallel-axis inertia and energy, c = cosine of initial small tilt
from upward vertical. Exact source answer is the limiting c=1 model;
finite nonzero tilt with 0<c<1 yields strictly smaller speed. -/
namespace PhysicsPilot.Range0151_0200.N0194
theorem energy (M L g c omega v : ℝ) (hM : 0<M) (hL : 0<L) (hg : 0<g)
    (hc : 0<c) (_hc1 : c≤1) (hv : 0≤v)
    (hI : (M*L^2/12 + M*(L/6)^2)*omega^2/2=M*g*(L/6)*c)
    (hvel : v=omega*(L/6)) :
    v^2=g*L*c/12 ∧ v=Real.sqrt (g*L*c/12) ∧
    (v=Real.sqrt (g*L/12) ↔ c=1) := by
  have hbase : M*L^2*omega^2/18=M*g*L*c/6 := by linear_combination hI
  have hmul : M*L*(L*omega^2-3*g*c)=0 := by linarith
  have h : L*omega^2-3*g*c=0 := (mul_eq_zero.mp hmul).resolve_left (mul_pos hM hL).ne'
  have hsq : v^2=g*L*c/12 := by rw [hvel]; nlinarith [congrArg (fun x : ℝ=>x*L) h]
  have hp : 0≤g*L*c/12 := by positivity
  have hr : v=Real.sqrt (g*L*c/12) := by rw [←hsq,Real.sqrt_sq hv]
  refine ⟨hsq,hr,?_⟩
  constructor
  · intro he
    have hv2 : v^2=g*L/12 := by rw [he,Real.sq_sqrt (by positivity)]
    have hh : (g*L)*(c-1)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_pos hg hL).ne')
  · intro he; rw [he,mul_one] at hr; exact hr
theorem finite_tilt_strict (g L c : ℝ) (hg : 0<g) (hL : 0<L) (hc : 0<c) (hc1 : c<1) :
    Real.sqrt (g*L*c/12)<Real.sqrt (g*L/12) := by
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith [mul_pos (mul_pos hg hL) (sub_pos.mpr hc1)]
#print axioms energy
#print axioms finite_tilt_strict
end PhysicsPilot.Range0151_0200.N0194
