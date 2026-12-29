import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
/-! dos Anjos–Oliveira–Azevedo, EPJ B 97 (2024), DOI10.1140/epjb/s10051-024-00750-z,
arXiv:2409.00229 pp4–5 Eqs(1)–(4). Positive normalized conductances/resistances,
unit-free numerical SI model with ideal series/parallel laws. Finite generation duality,
exact cumulative conductance/resistance relation, growth of reciprocal type-1 resistance,
and local source typo ("f_n→0", actually diverges). No duplicate claim for generic Fibonacci.
https://arxiv.org/pdf/2409.00229#page=4 -/
namespace PhysicsPilot.Range0001_0050.N0015
open scoped BigOperators
open Filter
noncomputable def g (x y : ℝ) : ℕ→ℝ
  | 0=>x
  | 1=>y
  | n+2=>g x y n+g x y (n+1)
noncomputable def parallel (x y : ℝ) := 1/(1/x+1/y)
noncomputable def r1 (a b : ℝ) (n : ℕ) := 1/g (1/a) (1/b) n
noncomputable def r2 (a b : ℝ) (n : ℕ) := g a b n
theorem positive (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) : 0<g a b n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more n h1 h2 => change 0<g a b n+g a b (n+1); positivity
theorem generation (a b : ℝ) (n : ℕ) :
    r1 a b (n+2)=parallel (r1 a b n) (r1 a b (n+1)) ∧
    r2 a b (n+2)=r2 a b n+r2 a b (n+1) := by
  refine ⟨?_,rfl⟩
  unfold r1 parallel
  rw [g]
  simp
theorem dualCumulative (a b : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, r1 a b n) =
      (∑ n ∈ Finset.range N, 1/(r2 (1/a) (1/b) n)) := rfl

theorem growth (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) :
    (n+1:ℝ)*min a b ≤ g a b (n+1) := by
  have hmin (k : ℕ) : min a b≤g a b k := by
    induction k using Nat.twoStepInduction with
    | zero => exact min_le_left _ _
    | one => exact min_le_right _ _
    | more k h1 h2 =>
      change min a b≤g a b k+g a b (k+1)
      have hm : 0≤min a b := le_min ha.le hb.le
      linarith
  induction n with
  | zero => simp [g,min_le_right]
  | succ n ih =>
    change ((n+1:ℕ)+1:ℝ)*min a b≤g a b (n+2)
    rw [g]
    push_cast
    nlinarith [hmin n]

theorem diverges (a b : ℝ) (ha : 0<a) (hb : 0<b) : Tendsto (g a b) atTop atTop := by
  apply tendsto_atTop.2
  intro c
  have hm : 0<min a b := lt_min ha hb
  obtain ⟨N,hN⟩ := exists_nat_gt (c/min a b)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  cases n with
  | zero => omega
  | succ n =>
    have hn' : (N:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show N≤n+1 by omega)
    have hc := (div_lt_iff₀ hm).mp hN
    have hp := mul_le_mul_of_nonneg_right hn' hm.le
    linarith [growth a b ha hb n]
#print axioms diverges
#print axioms generation
#print axioms dualCumulative
#print axioms growth
#print axioms positive

end PhysicsPilot.Range0001_0050.N0015
