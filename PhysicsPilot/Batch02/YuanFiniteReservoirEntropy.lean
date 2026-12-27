import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Yuan–Ma–Sun, Phys Rev E 105 L022101 (2022), arXiv:2107.11342 p2 Eqs (1),(2),(6).
Constant positive heat capacities; positive absolute temperatures. Entropy balance and energy
balance are physical-model hypotheses. Derive common temperature and lost work.
https://arxiv.org/pdf/2107.11342#page=2 -/
namespace PhysicsBatch02.YuanFiniteReservoirEntropy
noncomputable section
def baseTemp (Ch Cc Th Tc : ℝ) : ℝ :=
  Real.exp ((Ch*Real.log Th+Cc*Real.log Tc)/(Ch+Cc))
def entropy (Ch Cc Th Tc T : ℝ) : ℝ :=
  Ch*Real.log (T/Th)+Cc*Real.log (T/Tc)
def work (Ch Cc Th Tc T : ℝ) : ℝ := Ch*(Th-T)-Cc*(T-Tc)

theorem temperature (Ch Cc Th Tc T σ : ℝ)
    (hCh : 0<Ch) (hCc : 0<Cc) (hTh : 0<Th) (hTc : 0<Tc) (hT : 0<T)
    (h : entropy Ch Cc Th Tc T=σ) :
    T=baseTemp Ch Cc Th Tc * Real.exp (σ/(Ch+Cc)) := by
  unfold entropy at h
  rw [Real.log_div hT.ne' hTh.ne',Real.log_div hT.ne' hTc.ne'] at h
  have hs : 0<Ch+Cc := by positivity
  have he : Real.log T = (Ch*Real.log Th+Cc*Real.log Tc)/(Ch+Cc)+σ/(Ch+Cc) := by
    field_simp [hs.ne']
    linarith [h]
  calc
    T=Real.exp (Real.log T) := (Real.exp_log hT).symm
    _=baseTemp Ch Cc Th Tc * Real.exp (σ/(Ch+Cc)) := by rw [he,Real.exp_add]; rfl

theorem weightedMean (Ch Cc Th Tc : ℝ) (hTh : 0<Th) (hTc : 0<Tc)
    (hCh : 0<Ch) (hCc : 0<Cc) :
    baseTemp Ch Cc Th Tc = Th ^ (Ch/(Ch+Cc)) * Tc ^ (Cc/(Ch+Cc)) := by
  have h : Ch+Cc≠0 := by positivity
  unfold baseTemp
  rw [Real.rpow_def_of_pos hTh,Real.rpow_def_of_pos hTc,←Real.exp_add]
  congr 1
  field_simp
  ring

theorem lostWork (Ch Cc Th Tc T σ : ℝ)
    (hCh : 0<Ch) (hCc : 0<Cc) (hTh : 0<Th) (hTc : 0<Tc) (hT : 0<T)
    (hσ : 0≤σ) (h : entropy Ch Cc Th Tc T=σ) :
    let Tb := baseTemp Ch Cc Th Tc
    work Ch Cc Th Tc Tb-work Ch Cc Th Tc T=(Ch+Cc)*(T-Tb) ∧
    0≤work Ch Cc Th Tc Tb-work Ch Cc Th Tc T := by
  dsimp
  have ht := temperature Ch Cc Th Tc T σ hCh hCc hTh hTc hT h
  have hb : 0<baseTemp Ch Cc Th Tc := Real.exp_pos _
  have he : 1≤Real.exp (σ/(Ch+Cc)) := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonneg hσ (by positivity))
  have hT' : baseTemp Ch Cc Th Tc ≤ T := by
    rw [ht]
    simpa using mul_le_mul_of_nonneg_left he hb.le
  have hf : work Ch Cc Th Tc (baseTemp Ch Cc Th Tc)-work Ch Cc Th Tc T=(Ch+Cc)*(T-baseTemp Ch Cc Th Tc) := by unfold work; ring
  refine ⟨hf,?_⟩
  rw [hf]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hT')
#print axioms temperature
#print axioms weightedMean
#print axioms lostWork
end
end PhysicsBatch02.YuanFiniteReservoirEntropy
