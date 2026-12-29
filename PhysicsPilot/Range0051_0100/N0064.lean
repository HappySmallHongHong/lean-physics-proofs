import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Theory of the flow-induced deformation of shallow compliant microchannels
with thick walls, Proceedings of the Royal Society A (2019), Eq.(4.5),
https://pmc.ncbi.nlm.nih.gov/articles/PMC6894534/
Leading-order incompressible Newtonian fluid model (small aspect ratios,
linearly elastic thick wall): q=C p[1+S1 κ p+S2 κ² p²+S3 κ³ p³].
C=wh0³/(12 μ l), κ=w/(Ebar h0). Source coefficients positive. Prove
strict increase with pressure, exact rigid limit, increased flow at the
same pressure, and strictly reduced positive pressure for matched flow.
-/
namespace PhysicsPilot.Range0051_0100.N0064

noncomputable def flow (C S₁ S₂ S₃ κ p : ℝ) :=
  C*p*(1+S₁*κ*p+S₂*κ^2*p^2+S₃*κ^3*p^3)

theorem flow_increases (C S₁ S₂ S₃ κ p₁ p₂ : ℝ)
    (hC : 0<C) (h1 : 0≤S₁) (h2 : 0≤S₂) (h3 : 0≤S₃)
    (hκ : 0≤κ) (hp : 0≤p₁) (hp' : p₁<p₂) :
    flow C S₁ S₂ S₃ κ p₁ < flow C S₁ S₂ S₃ κ p₂ := by
  have hp2 : 0≤p₂ := le_trans hp hp'.le
  have hbr : 0<1+S₁*κ*p₂+S₂*κ^2*p₂^2+S₃*κ^3*p₂^3 := by positivity
  have hbrle : 1+S₁*κ*p₁+S₂*κ^2*p₁^2+S₃*κ^3*p₁^3 ≤
      1+S₁*κ*p₂+S₂*κ^2*p₂^2+S₃*κ^3*p₂^3 := by
    have H1 := mul_le_mul_of_nonneg_left hp'.le (by positivity : 0≤S₁*κ)
    have H2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hp'.le 2) (by positivity : 0≤S₂*κ^2)
    have H3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hp'.le 3) (by positivity : 0≤S₃*κ^3)
    linarith
  unfold flow
  calc
    _ ≤ C*p₁*(1+S₁*κ*p₂+S₂*κ^2*p₂^2+S₃*κ^3*p₂^3) :=
      mul_le_mul_of_nonneg_left hbrle (mul_nonneg hC.le hp)
    _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp' hC) hbr

theorem rigid_limit (C S₁ S₂ S₃ p : ℝ) : flow C S₁ S₂ S₃ 0 p=C*p := by
  simp [flow]

theorem compliant_gain (C S₁ S₂ S₃ κ p : ℝ)
    (hC : 0<C) (h1 : 0<S₁) (h2 : 0≤S₂) (h3 : 0≤S₃)
    (hκ : 0<κ) (hp : 0<p) :
    C*p<flow C S₁ S₂ S₃ κ p := by
  have H1 : 0<S₁*κ*p := by positivity
  have H2 : 0≤S₂*κ^2*p^2 := by positivity
  have H3 : 0≤S₃*κ^3*p^3 := by positivity
  unfold flow
  calc C*p = (C*p)*1 := by ring
       _ < _ := mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem matched_flow_pressure_reduction (C S₁ S₂ S₃ κ p prigid : ℝ)
    (hC : 0<C) (h1 : 0<S₁) (h2 : 0≤S₂) (h3 : 0≤S₃)
    (hκ : 0<κ) (hp : 0<p)
    (hmatch : flow C S₁ S₂ S₃ κ p=C*prigid) :
    p<prigid := by
  have H := compliant_gain C S₁ S₂ S₃ κ p hC h1 h2 h3 hκ hp
  rw [hmatch] at H
  exact (mul_lt_mul_left hC).mp H

#print axioms flow_increases
#print axioms rigid_limit
#print axioms compliant_gain
#print axioms matched_flow_pressure_reduction
end PhysicsPilot.Range0051_0100.N0064
