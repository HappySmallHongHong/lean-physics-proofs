import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
open Filter Topology

/- AAPT 2014 Q38, 9 V, 3 kΩ supply, 1 kΩ discharge, 10µF, ideal switching after long open. Algebraic RC current model post-switch, seconds; not electronics design. -/
namespace PhysicsPilot.Range0201_0250.N0237

noncomputable def current (t : ℝ) := (3+9*Real.exp (-100*t))/1000
theorem switch_initial_and_limit_model :
    current 0 = 0.012 ∧ ∀ t : ℝ, 0 < t → 0.003 < current t ∧ current t < 0.012 := by
  constructor
  · norm_num [current]
  · intro t ht
    have he := Real.exp_pos (-100*t)
    have hh : Real.exp (-100*t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    unfold current
    constructor <;> linarith
theorem strict_decrease {s t : ℝ} (h : s<t) : current t < current s := by
  have he : Real.exp (-100*t) < Real.exp (-100*s) := Real.exp_lt_exp.mpr (by linarith)
  unfold current
  linarith
theorem circuit_endpoints (L R I0 Iinf : ℝ)
    (hL : 3000*L=9) (hR : 1000*R=9)
    (hJ : I0=L+R) (hsteady : Iinf=L) :
    L=0.003 ∧ R=0.009 ∧ I0=current 0 ∧ Iinf=0.003 := by
  norm_num [current]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
theorem steady_limit : Tendsto current atTop (𝓝 (0.003:ℝ)) := by
  have hlin : Tendsto (fun t:ℝ => -100*t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by norm_num)
  have he : Tendsto (fun t:ℝ => Real.exp (-100*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have h := ((he.const_mul (9:ℝ)).const_add (3:ℝ)).div_const (1000:ℝ)
  rw [show (0.003:ℝ)=3/1000 by norm_num]
  unfold current
  simpa [add_comm] using h
#print axioms steady_limit
#print axioms circuit_endpoints
#print axioms switch_initial_and_limit_model
#print axioms strict_decrease

end PhysicsPilot.Range0201_0250.N0237
