import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! Electronics15(18)4151 Eqs1–3 indoor humidity. Relative fraction h=RH/100,
Celsius T, positive Magnus coefficients a,b. Exclude T≤−b. Mathematical fit only. -/
namespace PhysicsBatch11.MagnusDewPointDepression
noncomputable def gamma (a b T h : ℝ) := Real.log h + a*T/(b+T)
noncomputable def dew (a b T h : ℝ) := b*gamma a b T h/(a-gamma a b T h)
theorem depression (a b T h : ℝ) (ha : 0<a) (hb : 0<b) (hT : 0<b+T)
    (hh : 0<h) (hh1 : h≤1) :
    0<a-gamma a b T h ∧ T-dew a b T h=-(b+T)*Real.log h/(a-gamma a b T h) ∧
    (dew a b T h=T ↔ h=1) ∧ dew a b T h≤T := by
  have hl : Real.log h≤0 := Real.log_nonpos hh.le hh1
  have hd : a-gamma a b T h=a*b/(b+T)-Real.log h := by
    unfold gamma;field_simp [hT.ne'];ring
  have hdpos : 0<a-gamma a b T h := by rw [hd]; exact sub_pos.mpr (lt_of_le_of_lt hl (by positivity))
  have hdep : T-dew a b T h=-(b+T)*Real.log h/(a-gamma a b T h) := by
    unfold dew;field_simp [hdpos.ne'];unfold gamma;field_simp [hT.ne'];ring
  refine ⟨hdpos,hdep,?_,?_⟩
  · constructor
    · intro he
      rw [he,sub_self] at hdep
      have hprod : -(b+T)*Real.log h=0 := by
        have := (div_eq_iff hdpos.ne').1 hdep.symm
        linarith
      have hlog : Real.log h=0 := (mul_eq_zero.mp hprod).resolve_left (by linarith)
      rw [← Real.log_one] at hlog
      exact (Real.strictMonoOn_log.injOn hh (by norm_num) hlog)
    · intro he; subst h; rw [Real.log_one] at hdep; simp at hdep; linarith
  · have hp : 0≤-(b+T)*Real.log h/(a-gamma a b T h) := div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hl) hdpos.le
    linarith
#print axioms depression
end PhysicsBatch11.MagnusDewPointDepression
