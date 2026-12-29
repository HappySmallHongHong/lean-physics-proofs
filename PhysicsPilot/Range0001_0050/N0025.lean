import Mathlib.Tactic
/-! S.M. Al-Jaber and I. Saadeddin, J. Appl. Math. Phys. 8 (2020),
doi:10.4236/jamp.2020.81004, §2 Eqs.6–13.
https://www.scirp.org/html/4-1721740_97558.htm
Ideal fully settled equal voltage steps, initially uncharged capacitor.
Per-step dissipation C(ΔV)²/2 assumed from classical RC model. -/
namespace PhysicsPilot.Range0001_0050.N0025
open Finset
open scoped BigOperators
noncomputable def voltage (V : ℝ) (N j : ℕ) : ℝ := V*j/N
noncomputable def stored (C V : ℝ) (N j : ℕ) : ℝ := C*(voltage V N j)^2/2
noncomputable def loss (C V : ℝ) (N j : ℕ) : ℝ :=
    ∑ k∈range j,C*(voltage V N (k+1)-voltage V N k)^2/2
theorem stored_formula (C V:ℝ) (N j:ℕ) :
    stored C V N j=C*(V*j/N)^2/2 := rfl
theorem loss_formula (C V:ℝ) (N j:ℕ) (hN:0<N) :
    loss C V N j=C*V^2*j/(2*(N:ℝ)^2) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  unfold loss
  have hs (k:ℕ) : voltage V N (k+1)-voltage V N k=V/N := by
    simp [voltage,Nat.cast_add]
    ring
  simp_rw [hs,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring
theorem input_energy (C V:ℝ) (N j:ℕ) (hN:0<N) :
    stored C V N j+loss C V N j=C*V^2*j*(j+1)/(2*(N:ℝ)^2) := by
  rw [stored_formula,loss_formula _ _ _ _ hN]
  have hn : (N:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  field_simp
  ring
theorem final_energy (C V:ℝ) (N:ℕ) (hN:0<N) :
    stored C V N N=C*V^2/2 ∧ loss C V N N=C*V^2/(2*N) := by
  rw [stored_formula,loss_formula _ _ _ _ hN]
  have hn : (N:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  constructor <;> (field_simp; try ring)
theorem more_steps_less_loss (C V:ℝ) (N M:ℕ) (hC:0<C) (hV:V≠0)
    (hN:0<N) (hNM:N<M) : loss C V M M < loss C V N N := by
  rw [(final_energy C V M (by omega)).2,(final_energy C V N hN).2]
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hNMr : (N:ℝ)<M := by exact_mod_cast hNM
  have hp : 0<C*V^2 := mul_pos hC (sq_pos_of_ne_zero hV)
  exact div_lt_div_of_pos_left hp (by positivity) (by linarith)
#print axioms loss_formula
#print axioms input_energy
#print axioms final_energy
#print axioms more_steps_less_loss
#print axioms stored_formula

end PhysicsPilot.Range0001_0050.N0025
