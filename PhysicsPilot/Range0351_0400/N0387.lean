import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://www.color.org/specifications/ICC.1-2022-05.pdf#page=113
namespace PhysicsPilot.Range0351_0400.N0387
noncomputable section

-- Printed real Bradford matrix; cone-ratio diagonal transform.
def cone (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0.8951*v.1+0.2664*v.2.1-0.1614*v.2.2,
   -0.7502*v.1+1.7135*v.2.1+0.0367*v.2.2,
   0.0389*v.1-0.0685*v.2.1+1.0296*v.2.2)
def det : ℝ := 0.8951*(1.7135*1.0296+0.0367*0.0685)
  -0.2664*(-0.7502*1.0296-0.0367*0.0389)
  -0.1614*(0.7502*0.0685-1.7135*0.0389)
theorem determinant_nonzero : det ≠ 0 := by norm_num [det]
theorem cone_injective (x y : ℝ × ℝ × ℝ) (h : cone x=cone y) : x=y := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) h
  have h3 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) h
  simp [cone] at h1 h2 h3
  apply Prod.ext
  · linarith
  apply Prod.ext <;> linarith
def adapt (a b x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (b.1/a.1*x.1,b.2.1/a.2.1*x.2.1,b.2.2/a.2.2*x.2.2)
theorem white_mapping (a b : ℝ × ℝ × ℝ) (ha : a.1≠0) (hb : a.2.1≠0) (hc : a.2.2≠0) :
    adapt a b a=b := by
  apply Prod.ext
  · simp [adapt,ha]
  apply Prod.ext <;> simp [adapt,hb,hc]
theorem composition (a b c x : ℝ × ℝ × ℝ)
    (ha : a.1≠0) (hb : a.2.1≠0) (hc : a.2.2≠0)
    (h1 : b.1≠0) (h2 : b.2.1≠0) (h3 : b.2.2≠0) :
    adapt b c (adapt a b x)=adapt a c x := by
  apply Prod.ext
  · simp only [adapt]; field_simp [ha,h1]; ring
  apply Prod.ext
  · simp only [adapt]; field_simp [hb,h2]; ring
  · simp only [adapt]; field_simp [hc,h3]; ring

end
#print axioms determinant_nonzero
#print axioms cone_injective
#print axioms white_mapping
#print axioms composition
end PhysicsPilot.Range0351_0400.N0387
