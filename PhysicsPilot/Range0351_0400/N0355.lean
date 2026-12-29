import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Conditional exact solar-normalized asteroseismic scaling relations, with t positive square root of normalized effective temperature. -/
-- Primary source: https://academic.oup.com/mnras/article-pdf/470/2/2069/18145362/stx1253.pdf#page=1
namespace PhysicsPilot.Range0351_0400.N0355
noncomputable section

theorem radius (d n t m r : ℝ) (hd : 0<d) (hr : 0<r)
  (h1 : d^2*r^3=m) (h2 : n*t*r^2=m) : r=n*t/d^2 := by
  have h : r^2*(d^2*r-n*t)=0 := by nlinarith
  have hz := (mul_eq_zero.mp h).resolve_left (by positivity)
  apply (eq_div_iff (by positivity : d^2≠0)).2
  nlinarith
theorem mass (d n t m r : ℝ) (hd : 0<d) (hr : 0<r)
  (h1 : d^2*r^3=m) (h2 : n*t*r^2=m) : m=n^3*t^3/d^4 := by
  rw [←h1,radius d n t m r hd hr h1 h2]
  field_simp [ne_of_gt hd]
  ring
theorem unique_pair (d n t m r m' r' : ℝ) (hd : 0<d) (hr : 0<r) (hr' : 0<r')
 (h1 : d^2*r^3=m) (h2 : n*t*r^2=m) (h1' : d^2*r'^3=m') (h2' : n*t*r'^2=m') :
  r=r' ∧ m=m' := by
  rw [radius d n t m r hd hr h1 h2,radius d n t m' r' hd hr' h1' h2',mass d n t m r hd hr h1 h2,mass d n t m' r' hd hr' h1' h2']
  exact ⟨rfl,rfl⟩

end
#print axioms radius
#print axioms mass
#print axioms unique_pair
end PhysicsPilot.Range0351_0400.N0355
