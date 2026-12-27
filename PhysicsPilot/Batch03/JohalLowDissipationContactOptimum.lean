import Mathlib.Tactic
/-! Ramandeep S. Johal, "Heat engines at optimal power: Low-dissipation
versus endoreversible model", arXiv:1704.00892v2 pp1–2, Eqs(3)–(9),(12)–(17).
Model only: D=(Th−Tc)ΔS>0 is reversible cycle work, a²,b²>0 are hot/cold
dissipation constants, contact times t,u>0. Adiabatic time neglected.
We derive a global upper bound and explicit attaining contact times.
https://arxiv.org/pdf/1704.00892v2#page=2 -/
namespace PhysicsBatch03.JohalLowDissipationContactOptimum
noncomputable def power (D a b t u : ℝ) := (D-a^2/t-b^2/u)/(t+u)
theorem dissipation (a b t u : ℝ) (ht : 0<t) (hu : 0<u) :
    (a+b)^2/(t+u)≤a^2/t+b^2/u := by
  have htu : 0<t+u := by positivity
  have htu' : 0<t*u := by positivity
  have rhs : a^2/t+b^2/u=(a^2*u+b^2*t)/(t*u) := by
    field_simp [ht.ne',hu.ne']
  rw [rhs]
  apply (div_le_div_iff₀ htu htu').2
  nlinarith [sq_nonneg (a*u-b*t)]
theorem maxPower (D a b t u : ℝ) (_hD : 0<D) (ha : 0<a) (hb : 0<b)
    (ht : 0<t) (hu : 0<u) :
    power D a b t u ≤ D^2/(4*(a+b)^2) := by
  have hsum : 0<a+b := by positivity
  have htu : 0<t+u := by positivity
  have hbound := dissipation a b t u ht hu
  have hfirst : power D a b t u ≤ (D-(a+b)^2/(t+u))/(t+u) := by
    unfold power
    exact div_le_div_of_nonneg_right (by linarith) htu.le
  apply hfirst.trans
  have h1 : (D-(a+b)^2/(t+u))/(t+u) =
      (D*(t+u)-(a+b)^2)/(t+u)^2 := by
    have hrew : D-(a+b)^2/(t+u)=(D*(t+u)-(a+b)^2)/(t+u) := by
      rw [sub_div,mul_div_cancel_right₀ _ htu.ne']
    rw [hrew,div_div]; ring_nf
  rw [h1]
  apply (div_le_div_iff₀ (sq_pos_of_pos htu) (by positivity : 0<4*(a+b)^2)).2
  nlinarith [sq_nonneg (D*(t+u)-2*(a+b)^2)]
theorem attainment (D a b : ℝ) (hD : 0<D) (ha : 0<a) (hb : 0<b) :
    power D a b (2*a*(a+b)/D) (2*b*(a+b)/D) = D^2/(4*(a+b)^2) := by
  have hsum : 0<a+b := by positivity
  have ht : 0<2*a*(a+b)/D := by positivity
  have hu : 0<2*b*(a+b)/D := by positivity
  unfold power
  have htemps : 2*a*(a+b)/D+2*b*(a+b)/D=2*(a+b)^2/D := by ring
  rw [htemps]
  have h1 : a^2/(2*a*(a+b)/D)=a*D/(2*(a+b)) := by
    field_simp [ha.ne',hsum.ne',hD.ne']
    ring
  have h2 : b^2/(2*b*(a+b)/D)=b*D/(2*(a+b)) := by
    field_simp [hb.ne',hsum.ne',hD.ne']
    ring
  rw [h1,h2]
  field_simp [hD.ne',hsum.ne']
  ring
#print axioms dissipation
#print axioms maxPower
#print axioms attainment
end PhysicsBatch03.JohalLowDissipationContactOptimum
