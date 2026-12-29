import Mathlib.Tactic
/- Source: https://www.mdpi.com/1424-8220/22/4/1691
Sensors 22(4)1691 Eqs2–4. Fixed effective length, temperature and γ idealized binary composition; linear molecular-mass mean. Abstract classroom acoustic gas model, no instrument design. -/
namespace PhysicsPilot.Range0201_0250.N0250
def mass (a b x : ℝ) := a+(b-a)*x
theorem inverse_fraction (a b x K f : ℝ) (hab:a<b) (_hK:0<K) (hf:0<f)
    (hm:0<mass a b x) (h:f^2=K/mass a b x) :
    x=(K/f^2-a)/(b-a) := by
  have ex := (eq_div_iff hm.ne').1 h
  have hf2 : 0<f^2 := by positivity
  have em : K/f^2=mass a b x := by
    apply (div_eq_iff hf2.ne').2
    linarith
  apply (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hab))).2
  rw [em]; unfold mass; ring
theorem heavier_fraction_lower_frequency (a b x y K f g : ℝ) (hab:a<b)
    (hxy:x<y) (hK:0<K) (hmx:0<mass a b x) (_hmy:0<mass a b y)
    (hf:0≤f) (_hg:0≤g)
    (h1:f^2=K/mass a b x) (h2:g^2=K/mass a b y) : g<f := by
  have hM : mass a b x < mass a b y := by
    unfold mass
    exact add_lt_add_left (mul_lt_mul_of_pos_left hxy (sub_pos.mpr hab)) _
  have hsq : g^2<f^2 := by
    rw [h1,h2]; exact div_lt_div_of_pos_left hK hmx hM
  nlinarith [sq_nonneg (f-g)]
#print axioms inverse_fraction
#print axioms heavier_fraction_lower_frequency
end PhysicsPilot.Range0201_0250.N0250
