import Mathlib.Tactic
import Mathlib.Data.Real.Pi.Bounds
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2012.pdf#page=9
AAPT PhysicsBowl 2012 Q37 exam p9 solution p4. Fermi estimate for an ordinary aluminum nail head's surface layer; approximate atomic radius 1 Angstrom, rounded density/molar mass/Avogadro number. Two distinct estimates, no claim of exact packing. -/
namespace PhysicsPilot.Range0251_0300.N0266
theorem projected_area_ratio (k R r : ℝ) (hk:0<k) (hr:0<r) :
    (k*R^2)/(k*r^2)=(R/r)^2 := by
  field_simp [hk.ne',hr.ne']
  ring
theorem area_estimate :
    ((1/200:ℝ)/(1/10000000000))^2=2500000000000000 := by norm_num
theorem volume_estimate (N : ℝ)
    (h : N=(Real.pi*(1/2)^2)*(2/100000000)*(27/10)/27*602000000000000000000000) :
    800000000000000<N ∧ N<1200000000000000 := by
  have hp1:=Real.pi_gt_three
  have hp2:=Real.pi_lt_d2
  norm_num at h
  constructor <;> nlinarith
#print axioms projected_area_ratio
#print axioms area_estimate
#print axioms volume_estimate
end PhysicsPilot.Range0251_0300.N0266
