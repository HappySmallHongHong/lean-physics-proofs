import Mathlib.Tactic
namespace PhysicsPilot.Batch09.CIEYogurtIndices
-- https://www.mdpi.com/2304-8158/12/18/3457 Eqs2,3,5,6.
-- Pure white reference (100,0,0) is a hypothetical reference, not the paper's
-- measured yogurt control. WI, chroma, YI only mathematical index relations.
theorem compatibility (L a b C WI YI : ℝ) (hL : 0<L)
    (hC : C=Real.sqrt (a^2+b^2))
    (hW : WI=100-Real.sqrt ((100-L)^2+a^2+b^2))
    (hY : YI=142.86*b/L) :
    (100-WI)^2=(100-L)^2+C^2 ∧
    (YI*L/142.86)^2≤C^2 ∧ WI≤100 := by
  have hc := Real.sq_sqrt (show 0≤a^2+b^2 by positivity)
  have hw := Real.sq_sqrt (show 0≤(100-L)^2+a^2+b^2 by positivity)
  have hy : YI*L/142.86=b := by rw [hY];field_simp
  rw [hy,hC,hW]
  have hs := Real.sqrt_nonneg ((100-L)^2+a^2+b^2)
  constructor
  · nlinarith
  · exact ⟨by nlinarith [sq_nonneg a],by linarith⟩
#print axioms compatibility
end PhysicsPilot.Batch09.CIEYogurtIndices
