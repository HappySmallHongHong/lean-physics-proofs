import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Primary source: https://www.itu.int/dms_pubrec/itu-r/rec/bt/R-REC-BT.709-6-201506-I!!PDF-E.pdf#page=6
namespace PhysicsPilot.Range0351_0400.N0386
noncomputable section

-- ITU analogue luma and color difference, no quantization convention.
def Y (r g b : ℝ) := 0.2126*r+0.7152*g+0.0722*b
def cb (r g b : ℝ) := (b-Y r g b)/1.8556
def cr (r g b : ℝ) := (r-Y r g b)/1.5748
def recoverR (y v : ℝ) := y+1.5748*v
def recoverB (y u : ℝ) := y+1.8556*u
def recoverG (y u v : ℝ) := (y-0.2126*recoverR y v-0.0722*recoverB y u)/0.7152
theorem inverse (r g b : ℝ) :
    recoverR (Y r g b) (cr r g b)=r ∧ recoverB (Y r g b) (cb r g b)=b ∧
    recoverG (Y r g b) (cb r g b) (cr r g b)=g := by
  unfold recoverG recoverR recoverB cr cb Y
  constructor
  · ring
  constructor <;> ring
theorem neutral_iff (r g b : ℝ) : cb r g b=0 ∧ cr r g b=0 ↔ r=g ∧ g=b := by
  unfold cb cr Y
  constructor
  · rintro ⟨h1,h2⟩
    have h1 := (div_eq_zero_iff.mp h1).resolve_right (by norm_num)
    have h2 := (div_eq_zero_iff.mp h2).resolve_right (by norm_num)
    constructor <;> linarith
  · rintro ⟨h1,h2⟩
    rw [h1,h2]
    constructor <;> ring
theorem bounded (r g b : ℝ) (hr : 0≤r) (hg : 0≤g) (hb : 0≤b)
    (hr1 : r≤1) (hg1 : g≤1) (hb1 : b≤1) : 0≤Y r g b ∧ Y r g b≤1 := by
  unfold Y
  constructor <;> linarith

end
#print axioms inverse
#print axioms neutral_iff
#print axioms bounded
end PhysicsPilot.Range0351_0400.N0386
