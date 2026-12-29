import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Perovskite/Silicon Tandem Solar Cells: From Detailed Balance Limit
Calculations to Photon Management, Nano-Micro Letters 11 (2019) 58,
Eq.(3),(4) and fill factor definition, DOI 10.1007/s40820-019-0287-8.
https://link.springer.com/article/10.1007/s40820-019-0287-8
Ideal illuminated diode model, output-current sign Jout = −Jsource,
positive short-circuit current, saturation current and voltage scale
a=kT/q. Exact open-circuit solution and strict fill-factor bound at every
voltage in the physical interval; positive output exists within it.
No claim of experimental efficiency or specific optimum voltage.
-/
namespace PhysicsPilot.Range0051_0100.N0059

noncomputable def current (Jsc J₀ a V : ℝ) :=
  Jsc-J₀*(Real.exp (V/a)-1)
noncomputable def voc (Jsc J₀ a : ℝ) := a*Real.log (Jsc/J₀+1)
noncomputable def power (Jsc J₀ a V : ℝ) := V*current Jsc J₀ a V

theorem voc_positive (Jsc J₀ a : ℝ) (hs : 0<Jsc) (h₀ : 0<J₀) (ha : 0<a) :
    0<voc Jsc J₀ a := by
  unfold voc
  apply mul_pos ha
  have H := div_pos hs h₀
  exact Real.log_pos (by linarith)

theorem open_circuit (Jsc J₀ a V : ℝ) (hs : 0<Jsc) (h₀ : 0<J₀) (ha : 0<a) :
    current Jsc J₀ a V=0 ↔ V=voc Jsc J₀ a := by
  have H : 0<Jsc/J₀+1 := by positivity
  have he : Real.exp (voc Jsc J₀ a/a)=Jsc/J₀+1 := by
    unfold voc
    rw [mul_div_cancel_left₀ _ (ne_of_gt ha),Real.exp_log H]
  constructor
  · intro h
    have hE : Real.exp (V/a)=Jsc/J₀+1 := by
      unfold current at h
      have hh : (Real.exp (V/a)-1)=Jsc/J₀ := by
        apply (eq_div_iff (ne_of_gt h₀)).mpr
        linarith
      linarith
    have hh := Real.exp_injective (hE.trans he.symm)
    exact (div_left_inj' (ne_of_gt ha)).mp hh
  · intro h
    unfold current
    rw [h,he]
    field_simp [ne_of_gt h₀]

theorem current_decreases (Jsc J₀ a V₁ V₂ : ℝ)
    (h₀ : 0<J₀) (ha : 0<a) (hV : V₁<V₂) :
    current Jsc J₀ a V₂<current Jsc J₀ a V₁ := by
  have h := Real.exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right ha).mpr hV)
  unfold current
  nlinarith [mul_lt_mul_of_pos_left h h₀]

theorem physical_power_bounds (Jsc J₀ a V : ℝ) (hs : 0<Jsc) (h₀ : 0<J₀) (ha : 0<a)
    (hV : 0≤V) (hV' : V≤voc Jsc J₀ a) :
    0≤power Jsc J₀ a V ∧ power Jsc J₀ a V<Jsc*voc Jsc J₀ a := by
  have hVoc := voc_positive Jsc J₀ a hs h₀ ha
  have hz := (open_circuit Jsc J₀ a (voc Jsc J₀ a) hs h₀ ha).mpr rfl
  have h0 : current Jsc J₀ a 0=Jsc := by simp [current]
  have hcur : 0≤current Jsc J₀ a V := by
    rcases lt_or_eq_of_le hV' with hv|rfl
    · have H := current_decreases Jsc J₀ a V (voc Jsc J₀ a) h₀ ha hv
      linarith
    · linarith
  have hcur2 : current Jsc J₀ a V≤Jsc := by
    rcases lt_or_eq_of_le hV with hv|hv
    · have H := current_decreases Jsc J₀ a 0 V h₀ ha hv
      linarith
    · rw [← hv,h0]
  refine ⟨mul_nonneg hV hcur,?_⟩
  unfold power
  rcases lt_or_eq_of_le hV' with hv|hv
  · calc
      V*current Jsc J₀ a V ≤ V*Jsc := mul_le_mul_of_nonneg_left hcur2 hV
      _ < Jsc*voc Jsc J₀ a := by simpa [mul_comm] using mul_lt_mul_of_pos_right hv hs
  · rw [hv,hz,mul_zero]
    positivity

theorem positive_interior_power (Jsc J₀ a : ℝ) (hs : 0<Jsc) (h₀ : 0<J₀) (ha : 0<a) :
    0<power Jsc J₀ a (voc Jsc J₀ a/2) := by
  have hv := voc_positive Jsc J₀ a hs h₀ ha
  have hz := (open_circuit Jsc J₀ a (voc Jsc J₀ a) hs h₀ ha).mpr rfl
  have hc := current_decreases Jsc J₀ a (voc Jsc J₀ a/2) (voc Jsc J₀ a) h₀ ha (by linarith)
  unfold power
  exact mul_pos (by positivity) (by linarith)

theorem maximum_fill_factor (Jsc J₀ a : ℝ) (hs : 0<Jsc) (h₀ : 0<J₀) (ha : 0<a) :
    ∃ Vm : ℝ, 0≤Vm ∧ Vm≤voc Jsc J₀ a ∧
      (∀ V : ℝ, 0≤V → V≤voc Jsc J₀ a → power Jsc J₀ a V≤power Jsc J₀ a Vm) ∧
      0<power Jsc J₀ a Vm/(Jsc*voc Jsc J₀ a) ∧ power Jsc J₀ a Vm/(Jsc*voc Jsc J₀ a)<1 := by
  have hVoc := voc_positive Jsc J₀ a hs h₀ ha
  have hc : Continuous (power Jsc J₀ a) := by unfold power current; fun_prop
  obtain ⟨Vm,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hVoc.le) hc.continuousOn
  obtain ⟨hl,hh⟩ := hm
  have hp := (physical_power_bounds Jsc J₀ a Vm hs h₀ ha hl hh).2
  have hmid : voc Jsc J₀ a/2 ∈ Set.Icc (0:ℝ) (voc Jsc J₀ a) := ⟨by linarith,by linarith⟩
  have hmidpos := positive_interior_power Jsc J₀ a hs h₀ ha
  have hP : 0<power Jsc J₀ a Vm := lt_of_lt_of_le hmidpos (hmax hmid)
  exact ⟨Vm,hl,hh,fun V hV hV' => hmax ⟨hV,hV'⟩,
    div_pos hP (mul_pos hs hVoc),(div_lt_one (mul_pos hs hVoc)).mpr hp⟩

#print axioms maximum_fill_factor
#print axioms voc_positive
#print axioms open_circuit
#print axioms current_decreases
#print axioms physical_power_bounds
#print axioms positive_interior_power
end PhysicsPilot.Range0051_0100.N0059
