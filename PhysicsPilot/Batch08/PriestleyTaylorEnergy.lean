import Mathlib.Tactic
namespace PhysicsPilot.Batch08.PriestleyTaylorEnergy
-- https://www.mdpi.com/2072-4292/6/1/880 Eqs3,9,10 conditional PT component energy-partition bound.
-- a is effective coefficient alpha*f_wet in the wet component; Q is its available radiation.
-- Not a whole-system or bare-alpha cap unless appropriate fractions are included.
theorem energy_bound (a d g Q : ℝ) (hd : 0<d) (hg : 0<g) (hQ : 0<Q) :
    a*d/(d+g)*Q≤Q ↔ a≤(d+g)/d := by
  have hp : 0<d+g := by positivity
  rw [mul_le_iff_le_one_left hQ, div_le_iff₀ hp, le_div_iff₀ hd]
  simp
#print axioms energy_bound
end PhysicsPilot.Batch08.PriestleyTaylorEnergy
