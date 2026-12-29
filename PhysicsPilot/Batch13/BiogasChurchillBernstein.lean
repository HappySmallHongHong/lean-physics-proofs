import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Sustainability 16 (2024) 7981 Eq12 dimensionless Nusselt correlation, Re,Pr>0 and Re*Pr≥.2; algebraic comparison only, no heat exchanger sizing. -/
namespace PhysicsBatch13.BiogasChurchillBernstein

noncomputable def nu (R P : ℝ) := 0.3 + (0.62*R^(1/2:ℝ)*P^(1/3:ℝ))/(1+(0.4/P)^(2/3:ℝ))^(1/4:ℝ) *
    (1+(R/282000)^(5/8:ℝ))^(4/5:ℝ)
theorem strict_Re (R S P : ℝ) (hR:0<R) (hRS:R<S) (hP:0<P)
    (_hdom:0.2≤R*P) :
    nu R P < nu S P := by
  have hS : 0<S := lt_trans hR hRS
  have h1 : R^(1/2:ℝ)<S^(1/2:ℝ) := Real.rpow_lt_rpow hR.le hRS (by norm_num)
  have h2 : (R/282000)^(5/8:ℝ)<(S/282000)^(5/8:ℝ) :=
    Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
  have h3 : (1+(R/282000)^(5/8:ℝ))^(4/5:ℝ) <
      (1+(S/282000)^(5/8:ℝ))^(4/5:ℝ) :=
    Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
  have hden : 0<(1+(0.4/P)^(2/3:ℝ))^(1/4:ℝ) := by positivity
  have hc : 0<0.62*P^(1/3:ℝ) := by positivity
  have h4 : (0.62*R^(1/2:ℝ)*P^(1/3:ℝ))/(1+(0.4/P)^(2/3:ℝ))^(1/4:ℝ) <
      (0.62*S^(1/2:ℝ)*P^(1/3:ℝ))/(1+(0.4/P)^(2/3:ℝ))^(1/4:ℝ) := by
    apply div_lt_div_of_pos_right _ hden
    nlinarith [mul_pos (sub_pos.mpr h1) hc]
  unfold nu
  exact add_lt_add_left (mul_lt_mul h4 h3.le (by positivity) (by positivity)) _
#print axioms strict_Re

end PhysicsBatch13.BiogasChurchillBernstein
