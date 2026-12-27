import Mathlib.Tactic
/-! Photonics 9 (2022) 841 Eq.(8), three-term Sellmeier formula for civilian echelle spectroscopy.
https://www.mdpi.com/2304-6732/9/11/841
Use x=λ²; on any common interval not crossing a pole Li, with Ki,Li positive,
each term Ki*x/(x−Li) strictly decreases. This is only material dispersion;
LiF has a zero coefficient in Table 2 and is outside the all-positive three-term theorem. -/
namespace PhysicsBatch07.SellmeierSpectrometerBranch
noncomputable def term (K L x:ℝ) : ℝ := K*x/(x-L)
theorem difference (K L x y:ℝ) (hx:x-L≠0) (hy:y-L≠0) :
    term K L x-term K L y=K*L*(y-x)/((x-L)*(y-L)) := by
  unfold term
  field_simp; ring
theorem decreasing_same_branch (K L x y:ℝ) (hK:0<K) (hL:0<L) (hxy:x<y)
    (branch:0<(x-L)*(y-L)) : term K L y<term K L x := by
  have hx:x-L≠0 := by
    intro h; rw [h,zero_mul] at branch; linarith
  have hy:y-L≠0 := by
    intro h; rw [h,mul_zero] at branch; linarith
  have h:=difference K L x y hx hy
  have hp:0<K*L*(y-x)/((x-L)*(y-L)):=div_pos (mul_pos (mul_pos hK hL) (sub_pos.mpr hxy)) branch
  linarith
noncomputable def indexSquared (K1 L1 K2 L2 K3 L3 x:ℝ) : ℝ :=
    1+term K1 L1 x+term K2 L2 x+term K3 L3 x
theorem full_decrease (K1 L1 K2 L2 K3 L3 x y:ℝ) (hK1:0<K1) (hL1:0<L1)
    (hK2:0<K2) (hL2:0<L2) (hK3:0<K3) (hL3:0<L3) (hxy:x<y)
    (b1:0<(x-L1)*(y-L1)) (b2:0<(x-L2)*(y-L2)) (b3:0<(x-L3)*(y-L3)) :
    indexSquared K1 L1 K2 L2 K3 L3 y < indexSquared K1 L1 K2 L2 K3 L3 x := by
  have h1:=decreasing_same_branch K1 L1 x y hK1 hL1 hxy b1
  have h2:=decreasing_same_branch K2 L2 x y hK2 hL2 hxy b2
  have h3:=decreasing_same_branch K3 L3 x y hK3 hL3 hxy b3
  unfold indexSquared
  linarith
#print axioms difference
#print axioms decreasing_same_branch
#print axioms full_decrease
end PhysicsBatch07.SellmeierSpectrometerBranch
