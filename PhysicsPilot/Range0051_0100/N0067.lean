import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic
/-! AAPT 2023 PhysicsBowl Q20, p.5. Diagram verified:
80 N at 35° above negative x, 60 N along positive x, 40 N at 45° below
positive x; mass3kg. Exact trigonometric components; rigorously bounded
acceleration magnitude under Newtonian vector force model.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=5 -/
namespace PhysicsPilot.Range0051_0100.N0067
private theorem bounds5 :
    0.0870<Real.sin (Real.pi/36) ∧ Real.sin (Real.pi/36)<0.0873 ∧
    0.9961<Real.cos (Real.pi/36) ∧ Real.cos (Real.pi/36)<0.9963 := by
  let x:=Real.pi/36
  have hx:0<x := by dsimp [x]; positivity
  have hxlo:0.08726<x := by dsimp [x]; linarith [Real.pi_gt_d4]
  have hxhi:x<0.0873 := by dsimp [x]; linarith [Real.pi_lt_d4]
  have hsmall:x≤1 := by linarith
  have hcube:x^3≤(0.09:ℝ)^3:=pow_le_pow_left₀ hx.le (by linarith) 3
  have hslo:0.0870<Real.sin x := by linarith [Real.sin_gt_sub_cube hx hsmall]
  have hshi:Real.sin x<0.0873 := (Real.sin_lt hx).trans hxhi
  have hcp:0<Real.cos x := by apply Real.cos_pos_of_mem_Ioo; simp [x]; constructor <;> linarith [Real.pi_pos]
  have hsc:=Real.sin_sq_add_cos_sq x
  have hslo2 : (0.0870:ℝ)^2≤(Real.sin x)^2 :=
    pow_le_pow_left₀ (by norm_num) hslo.le 2
  have hshi2 : (Real.sin x)^2≤(0.0873:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) hshi.le 2
  refine ⟨hslo,hshi,?_,?_⟩
  · by_contra! h
    have hh := pow_le_pow_left₀ hcp.le h 2
    nlinarith
  · by_contra! h
    have hh := pow_le_pow_left₀ (show (0:ℝ)≤0.9963 by norm_num) h 2
    nlinarith
private theorem sqrt2bounds : (1.4142:ℝ)<Real.sqrt 2 ∧ Real.sqrt 2<1.4143 := by
  have h:=Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hn:=Real.sqrt_nonneg (2:ℝ)
  constructor
  · by_contra! hh
    have hh' := pow_le_pow_left₀ hn hh 2
    linarith
  · by_contra! hh
    have hh' := pow_le_pow_left₀ (show (0:ℝ)≤1.4143 by norm_num) hh 2
    linarith
private theorem sqrt3bounds : (1.7320:ℝ)<Real.sqrt 3 ∧ Real.sqrt 3<1.7321 := by
  have h:=Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hn:=Real.sqrt_nonneg (3:ℝ)
  constructor
  · by_contra! hh
    have hh' := pow_le_pow_left₀ hn hh 2
    linarith
  · by_contra! hh
    have hh' := pow_le_pow_left₀ (show (0:ℝ)≤1.7321 by norm_num) hh 2
    linarith
private theorem bounds35 :
    0.5733<Real.sin (7*Real.pi/36) ∧ Real.sin (7*Real.pi/36)<0.5739 ∧
    0.8189<Real.cos (7*Real.pi/36) ∧ Real.cos (7*Real.pi/36)<0.8195 := by
  obtain ⟨hslo,hshi,hclo,hchi⟩:=bounds5
  obtain ⟨hrlo,hrhi⟩:=sqrt3bounds
  have hangle:7*Real.pi/36=Real.pi/6+Real.pi/36 := by ring
  rw [hangle, Real.sin_add, Real.cos_add, Real.sin_pi_div_six,Real.cos_pi_div_six]
  have hcl : (1.7320:ℝ)*0.9961≤Real.sqrt 3*Real.cos (Real.pi/36) :=
    mul_le_mul hrlo.le hclo.le (by norm_num) (by positivity)
  have hch : Real.sqrt 3*Real.cos (Real.pi/36)≤(1.7321:ℝ)*0.9963 :=
    mul_le_mul hrhi.le hchi.le (by linarith) (by norm_num)
  have hsl : (1.7320:ℝ)*0.0870≤Real.sqrt 3*Real.sin (Real.pi/36) :=
    mul_le_mul hrlo.le hslo.le (by norm_num) (by positivity)
  have hsh : Real.sqrt 3*Real.sin (Real.pi/36)≤(1.7321:ℝ)*0.0873 :=
    mul_le_mul hrhi.le hshi.le (by linarith) (by norm_num)
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
theorem answer (Fx Fy a:ℝ) (ha:0≤a)
    (hx:Fx= -80*Real.cos (7*Real.pi/36)+60+40*Real.cos (Real.pi/4))
    (hy:Fy=80*Real.sin (7*Real.pi/36)-40*Real.sin (Real.pi/4))
    (hmag:(3*a)^2=Fx^2+Fy^2) :
    9.54<a ∧ a<9.64 := by
  rw [Real.cos_pi_div_four] at hx
  rw [Real.sin_pi_div_four] at hy
  obtain ⟨hslo,hshi,hclo,hchi⟩:=bounds35
  obtain ⟨hrlo,hrhi⟩:=sqrt2bounds
  have hxl:22.72<Fx := by linarith
  have hxh:Fx<22.78 := by linarith
  have hyl:17.57<Fy := by linarith
  have hyh:Fy<17.64 := by linarith
  have hxl2:=pow_le_pow_left₀ (show (0:ℝ)≤22.72 by norm_num) hxl.le 2
  have hxh2:=pow_le_pow_left₀ (show 0≤Fx by linarith) hxh.le 2
  have hyl2:=pow_le_pow_left₀ (show (0:ℝ)≤17.57 by norm_num) hyl.le 2
  have hyh2:=pow_le_pow_left₀ (show 0≤Fy by linarith) hyh.le 2
  constructor
  · by_contra! h
    have hh:=pow_le_pow_left₀ ha h 2
    nlinarith
  · by_contra! h
    have hh:=pow_le_pow_left₀ (show (0:ℝ)≤9.64 by norm_num) h 2
    nlinarith
#print axioms answer
#print axioms bounds5
#print axioms sqrt2bounds
#print axioms sqrt3bounds
#print axioms bounds35

end PhysicsPilot.Range0051_0100.N0067
