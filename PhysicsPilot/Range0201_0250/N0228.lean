import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Foods 12 (2023) 2283 Eqs3–5, two positive mass fractions and densities; source parallel and perpendicular scalar mixture models, W/(m K). -/
namespace PhysicsPilot.Range0201_0250.N0228

noncomputable def weights (m n r s:ℝ) := (m/r)/(m/r+n/s)
noncomputable def parallel (w a b:ℝ) := w*a+(1-w)*b
noncomputable def perpendicular (w a b:ℝ) := 1/(w/a+(1-w)/b)
theorem positive_weight (m n r s:ℝ) (hm:0<m) (hn:0<n) (hr:0<r) (hs:0<s) :
    0<weights m n r s ∧ weights m n r s<1 := by
  have h1 : 0<m/r := by positivity
  have h2 : 0<n/s := by positivity
  unfold weights
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (by linarith)
theorem mixture_gap (w a b:ℝ) (hw:0<w) (hw1:w<1) (ha:0<a) (hb:0<b) :
    parallel w a b-perpendicular w a b =
      w*(1-w)*(a-b)^2/(w*b+(1-w)*a) := by
  have hp:0<1-w := by linarith
  have hd : w*b+(1-w)*a≠0 := by positivity
  have hd2 : w/a+(1-w)/b ≠ 0 := by positivity
  unfold parallel perpendicular
  field_simp [hd,hd2,ne_of_gt ha,ne_of_gt hb]
  ring
theorem mass_density_gap (m n r s a b:ℝ) (hm:0<m) (hn:0<n)
    (hr:0<r) (hs:0<s) (ha:0<a) (hb:0<b) :
    parallel (weights m n r s) a b - perpendicular (weights m n r s) a b =
      (m/r)*(n/s)*(a-b)^2 / ((m/r+n/s)*((m/r)*b+(n/s)*a)) := by
  have h1 : 0<m/r := by positivity
  have h2 : 0<n/s := by positivity
  obtain ⟨hw,hw1⟩ := positive_weight m n r s hm hn hr hs
  rw [mixture_gap _ _ _ hw hw1 ha hb]
  unfold weights
  let x:=m/r
  let y:=n/s
  change (x/(x+y))*(1-x/(x+y))*(a-b)^2/
      ((x/(x+y))*b+(1-x/(x+y))*a)=x*y*(a-b)^2/((x+y)*(x*b+y*a))
  have hx:0<x := h1
  have hy:0<y := h2
  have hh : x+y≠0 := by positivity
  have hden : x*b+y*a≠0 := by positivity
  have hsub : 1-x/(x+y)=y/(x+y) := by
    field_simp [hh]
  rw [hsub]
  rw [show x/(x+y)*b+y/(x+y)*a=(x*b+y*a)/(x+y) by
    field_simp [hh]]
  field_simp [hh,hden]
  ring
#print axioms mass_density_gap
#print axioms positive_weight
#print axioms mixture_gap

end PhysicsPilot.Range0201_0250.N0228
