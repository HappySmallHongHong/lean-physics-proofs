import Mathlib

/- Source: https://cie.co.at/eilvterm/17-23-073
CIE 1976 UCS chromaticity of nonnegative tristimuli. Scale invariance and inverse with fixed Y. -/
namespace PhysicsPilot.Range0301_0350.N0333
noncomputable section

def den (x y z : ℝ) := x+15*y+3*z
def u (x y z : ℝ) := 4*x/den x y z
def v (x y z : ℝ) := 9*y/den x y z
theorem scale (x y z s : ℝ) (hs : s≠0) (hd : den x y z ≠ 0) :
  u (s*x) (s*y) (s*z)=u x y z ∧ v (s*x) (s*y) (s*z)=v x y z := by
  have hd2 : den (s*x) (s*y) (s*z)=s*den x y z := by unfold den; ring
  unfold u v
  rw [hd2]
  constructor <;> field_simp [hs,hd] <;> ring
theorem simplex (x y z : ℝ) (hx : 0≤x) (hy : 0<y) (hz : 0≤z) :
  u x y z/4+5*v x y z/3≤1 := by
  have hd : 0<den x y z := by unfold den; positivity
  unfold u v
  calc
    4*x/den x y z/4+5*(9*y/den x y z)/3 = (x+15*y)/den x y z := by field_simp [ne_of_gt hd]; ring
    _ ≤ 1 := (div_le_one hd).2 (by unfold den; linarith)
theorem inverse_x (x y z : ℝ) (hx : 0≤x) (hy : 0<y) (hz : 0≤z) :
  9*y*u x y z/(4*v x y z)=x := by
  have hd : 0<den x y z := by unfold den; positivity
  unfold u v
  field_simp [ne_of_gt hd,ne_of_gt hy]
  ring

theorem inverse_z (x y z : ℝ) (hx : 0≤x) (hy : 0<y) (hz : 0≤z) :
  (9*y/v x y z - (9*y*u x y z/(4*v x y z)) - 15*y)/3=z := by
  rw [inverse_x x y z hx hy hz]
  have hd : 0<den x y z := by unfold den; positivity
  unfold v den
  unfold den at hd
  field_simp [ne_of_gt hd,ne_of_gt hy]
  ring
end
#print axioms scale
#print axioms simplex
#print axioms inverse_x
#print axioms inverse_z
end PhysicsPilot.Range0301_0350.N0333
