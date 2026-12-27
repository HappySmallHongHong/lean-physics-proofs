import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-! Beatty and Young, "Finite amplitude, horizontal motion of a load symmetrically
supported between isotropic hyperelastic springs", Int. J. Non-Linear Mechanics
47 (2012), 166–172, DOI 10.1016/j.ijnonlinmec.2011.04.004, equations (2.1)–(2.3),
(2.6)–(2.12), and small-amplitude frequency comparison after (3.5).
https://pmc.ncbi.nlm.nih.gov/articles/PMC3413294/
The model assumes two identical, uniform springs of undeformed length L>0 and
mass m, uniform affine longitudinal deformation, no buckling, wave motion,
gravity or dissipation, with a load of mass M and dimensionless displacement ξ.
The velocity at reference position X is (X/L)*v, where v is load velocity.
This is an ideal-model mathematical consequence, not a proof of physical
constituent laws or an exact assertion for all real springs. -/
namespace PhysicsBatch02.BeattyYoungSymmetricSpringEffectiveMass
noncomputable section
open MeasureTheory intervalIntegral
def stretchLeft (l0 xi : ℝ) := l0+xi
def stretchRight (l0 xi : ℝ) := l0-xi
theorem admissible (l0 xi : ℝ) :
    (0<stretchLeft l0 xi ∧ 0<stretchRight l0 xi) ↔ -l0<xi ∧ xi<l0 := by
  unfold stretchLeft stretchRight
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
def strainEnergy (W : ℝ → ℝ) (l0 xi : ℝ) : ℝ :=
    W (stretchLeft l0 xi)+W (stretchRight l0 xi)
theorem evenPotential (W : ℝ → ℝ) (l0 xi : ℝ) :
    strainEnergy W l0 (-xi)=strainEnergy W l0 xi := by
  unfold strainEnergy stretchLeft stretchRight
  rw [← sub_eq_add_neg,sub_neg_eq_add,add_comm]

def springEnergy (m L v : ℝ) : ℝ :=
    ∫ X in (0:ℝ)..L, (1/2)*(m/L)*((X/L)*v)^2

theorem springIntegral (m L v : ℝ) (hL : 0<L) :
    springEnergy m L v = (1/2)*(m/3)*v^2 := by
  unfold springEnergy
  have hf : (fun X : ℝ => (1/2)*(m/L)*((X/L)*v)^2) =
      fun X : ℝ => ((1/2)*m*v^2/L^3)*X^2 := by
    funext X
    field_simp
    ring
  rw [hf,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  field_simp
  ring

def totalEnergy (m M L A l0 xi xiDot : ℝ) (W : ℝ → ℝ) :=
    (1/2)*M*(L*xiDot)^2+2*springEnergy m L (L*xiDot)+A*L*strainEnergy W l0 xi

def effectiveMass (m M : ℝ) := M+2*m/3

theorem energyReduction (m M L A l0 xi xiDot : ℝ) (W : ℝ → ℝ) (hL:0<L) :
    totalEnergy m M L A l0 xi xiDot W =
      (1/2)*effectiveMass m M*L^2*xiDot^2 + A*L*strainEnergy W l0 xi := by
  unfold totalEnergy effectiveMass
  rw [springIntegral _ _ _ hL]
  ring

theorem uniqueEffectiveMass (m M L q : ℝ) (hL : 0<L)
    (h : ∀ v : ℝ, (1/2)*M*v^2+2*springEnergy m L v=(1/2)*q*v^2) :
    q=effectiveMass m M := by
  have hh := h 1
  rw [springIntegral _ _ _ hL] at hh
  unfold effectiveMass
  norm_num at hh
  linarith

theorem frequencyLower (m M k : ℝ) (hm : 0<m) (hM : 0<M) (hk : 0<k) :
    Real.sqrt (k/effectiveMass m M) < Real.sqrt (k/M) := by
  have h : 0<effectiveMass m M := by unfold effectiveMass; linarith
  apply Real.sqrt_lt_sqrt (by positivity : 0≤k/effectiveMass m M)
  apply (div_lt_div_iff₀ h hM).2
  unfold effectiveMass
  nlinarith
#print axioms admissible
#print axioms evenPotential
#print axioms springIntegral
#print axioms energyReduction
#print axioms uniqueEffectiveMass
#print axioms frequencyLower
end
end PhysicsBatch02.BeattyYoungSymmetricSpringEffectiveMass
