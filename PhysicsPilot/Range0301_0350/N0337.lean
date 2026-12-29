import Mathlib

/- Source: https://www.mdpi.com/2073-4360/17/13/1718
Smith empirical equilibrium moisture law with positive coefficient B and decimal water activity. -/
namespace PhysicsPilot.Range0301_0350.N0337
noncomputable section

def moisture (a b w : ℝ) := a-b*Real.log (1-w)
theorem increasing (a b x y : ℝ) (hb : 0<b) (hxy : x<y) (hy : y<1) :
  moisture a b x < moisture a b y := by
  have hh := Real.log_lt_log (show 0<1-y by linarith) (show 1-y<1-x by linarith)
  unfold moisture
  nlinarith
theorem inverse (a b w : ℝ) (hb : 0<b) (hw : w<1) :
  1-Real.exp ((a-moisture a b w)/b)=w := by
  have h : (a-moisture a b w)/b=Real.log (1-w) := by
    unfold moisture
    field_simp [ne_of_gt hb]
  rw [h,Real.exp_log (by linarith : 0<1-w)]
  ring

end
#print axioms increasing
#print axioms inverse
end PhysicsPilot.Range0301_0350.N0337
