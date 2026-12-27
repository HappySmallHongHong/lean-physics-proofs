import Mathlib.Tactic

/-! Polymers 13 (2021) 2545, two coefficient Cauchy Eq (1), partial dispersion estimated via Eq (3) or Eq (4). For exact two nonzero wavelength readings, recover coefficients and predict a third nonzero wavelength reading; real-field division is totalized outside that physical branch. No empirical correlation or uniqueness of full optical thickness fit asserted. https://www.mdpi.com/2073-4360/13/15/2545 -/
namespace PhysicsBatch06.CauchyPolymerTwoPoint
noncomputable def index (A B lam:ℝ):ℝ := A+B/lam^2
theorem coefficient (A B u v nu nv:ℝ) (_hu:u≠0) (_hv:v≠0)
    (hx:1/u^2-1/v^2≠0) (h₁:nu=index A B u) (h₂:nv=index A B v) :
    B=(nu-nv)/(1/u^2-1/v^2) := by
  apply (eq_div_iff hx).2
  rw [h₁,h₂]
  unfold index
  ring
theorem predict (A B u v w nu nv:ℝ) (hu:u≠0) (hv:v≠0)
    (hx:1/u^2-1/v^2≠0) (h₁:nu=index A B u) (h₂:nv=index A B v) :
    index A B w=nv+(nu-nv)/(1/u^2-1/v^2)*(1/w^2-1/v^2) := by
  rw [← coefficient A B u v nu nv hu hv hx h₁ h₂, h₂]
  unfold index
  ring
theorem unique_coefficients (A B A' B' u v:ℝ) (hu:u≠0) (hv:v≠0)
    (hx:1/u^2-1/v^2≠0)
    (h₁:index A B u=index A' B' u) (h₂:index A B v=index A' B' v) :
    A=A' ∧ B=B' := by
  have h := coefficient A B u v (index A' B' u) (index A' B' v) hu hv hx h₁.symm h₂.symm
  have h' := coefficient A' B' u v (index A' B' u) (index A' B' v) hu hv hx rfl rfl
  have hb:B=B' := h.trans h'.symm
  rw [hb] at h₁
  unfold index at h₁
  exact ⟨by linarith,hb⟩
#print axioms coefficient
#print axioms predict
#print axioms unique_coefficients
end PhysicsBatch06.CauchyPolymerTwoPoint
