import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-! Foods 14(16)2889 Eqs1–3 refractometric Brix→Baumé→specific gravity→estimated sugar. Algebraic inverse of composed rational calibration on Brix≥0 below pole; not assay validation or true soluble sugar in complex mixtures. -/
namespace PhysicsPilot.Batch10.BrixSugarSpecificGravity
noncomputable def sg (x : ℝ) := 145/(145-(x+1.6)/1.905)
noncomputable def sugar (x : ℝ) := x*sg x*10*0.9982
theorem inverse (x : ℝ) (hx : 0≤x) (h : x<145*1.905-1.6) :
    0<sg x ∧ 0≤sugar x ∧
    x=(145*1.905-1.6)*sugar x/(sugar x+145*1.905*10*0.9982) := by
  have hp : 0<145-(x+1.6)/1.905 := by norm_num at h ⊢; linarith
  have hsg : 0<sg x := by unfold sg; positivity
  have hs : 0≤sugar x := by unfold sugar; positivity
  refine ⟨hsg,hs,?_⟩
  have hd : 0<sugar x+145*1.905*10*0.9982 := by positivity
  apply (eq_div_iff hd.ne').2
  have hsg' : sg x*(145*1.905-1.6-x)=145*1.905 := by
    calc
      _ = sg x*(145-(x+1.6)/1.905)*1.905 := by ring
      _ = _ := by rw [show sg x*(145-(x+1.6)/1.905)=145 by unfold sg; exact div_mul_cancel₀ 145 hp.ne']
  unfold sugar
  linear_combination - (x*10*0.9982)*hsg'
#print axioms inverse
end PhysicsPilot.Batch10.BrixSugarSpecificGravity
