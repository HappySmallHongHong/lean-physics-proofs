import Mathlib.Tactic
/-! AAPT PhysicsBowl 2026 Q32 p.7. Ideal fixed positive DC source voltage V,
positive branch resistances Ω, identical polarity, independent parallel branches
with Ohm-law current and additive KCL. Show adding any finite nonempty set of
positive-resistance lamps increases total current; no claim of real supply regulation.
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=7 -/
namespace PhysicsPilot.Range0001_0050.N0037
open scoped BigOperators
noncomputable def current {ι : Type*} (s : Finset ι) (V : ℝ) (r : ι→ℝ) :=
  ∑ i ∈ s, V/r i
theorem addParallel {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι)
    (hi : i∉s) (V : ℝ) (r : ι→ℝ) (hV : 0<V) (hr : 0<r i) :
    current s V r < current (insert i s) V r := by
  unfold current
  rw [Finset.sum_insert hi]
  linarith [div_pos hV hr]
theorem addGroup {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (hdis : Disjoint s t) (hne : t.Nonempty) (V : ℝ) (r : ι→ℝ)
    (hV : 0<V) (hr : ∀ i∈t, 0<r i) :
    current s V r < current (s∪t) V r := by
  unfold current
  rw [Finset.sum_union hdis]
  have hp : 0<∑ i ∈ t, V/r i := Finset.sum_pos (fun i hi => div_pos hV (hr i hi)) hne
  linarith
#print axioms addParallel
#print axioms addGroup
end PhysicsPilot.Range0001_0050.N0037
