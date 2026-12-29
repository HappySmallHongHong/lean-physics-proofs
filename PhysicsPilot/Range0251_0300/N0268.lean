import Mathlib.Tactic
/- Source: https://www.aapt.org/programs/physicsbowl/upload/PhysicsBowl_2012.pdf#page=10
AAPT PhysicsBowl 2012 Q44 p10. Ideal monatomic cycle along A(P,V), B(P,2V), C(2P,2V), D(2P,V), internal energy 3PV/2. Abstract heat/work bookkeeping, no real refrigeration procedure. -/
namespace PhysicsPilot.Range0251_0300.N0268
noncomputable def energy (P V : ℝ) := 3*P*V/2
noncomputable def heat (P₁ V₁ P₂ V₂ W : ℝ) := energy P₂ V₂-energy P₁ V₁+W
theorem heat_cycle (P V : ℝ) (_hp:0<P) (_hv:0<V) :
    heat P V P (2*V) (P*V)=5*P*V/2 ∧
    heat P (2*V) (2*P) (2*V) 0=3*P*V ∧
    heat (2*P) (2*V) (2*P) V (-2*P*V)= -5*P*V ∧
    heat (2*P) V P V 0= -3*P*V/2 := by
  unfold heat energy
  repeat' constructor <;> ring
theorem coefficient_performance (P V : ℝ) (hp:0<P) (hv:0<V) :
    (heat P V P (2*V) (P*V)+heat P (2*V) (2*P) (2*V) 0)/(2*P*V-P*V)=11/2 := by
  obtain ⟨h1,h2,_,_⟩:=heat_cycle P V hp hv
  rw [h1,h2,show 2*P*V-P*V=P*V by ring]
  field_simp [hp.ne',hv.ne']; ring
#print axioms heat_cycle
#print axioms coefficient_performance
end PhysicsPilot.Range0251_0300.N0268
