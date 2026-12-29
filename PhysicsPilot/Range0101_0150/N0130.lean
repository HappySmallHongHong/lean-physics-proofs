import Mathlib.Tactic
namespace PhysicsPilot.Range0101_0150.N0130
-- AAPT 2019 Q24-25 p6: ideal 12V capacitor bridge, top 100/400Ω, bottom 300/200Ω.
-- At t=0 capacitor voltage is zero; ideal common midpoint and KCL.
theorem initial (v a b c d i : ℝ)
    (ha : 100*a=12-v) (hb : 400*b=12-v) (hc : 300*c=v)
    (hd : 200*d=v) (hk : a+b=c+d) (hi : i=a-c) :
    a=0.048 ∧ b=0.012 ∧ c=0.024 ∧ d=0.036 ∧ i=0.024 := by
  have hv : v=7.2 := by linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
-- Steady branch currents in amperes; capacitor charge in microcoulombs.
theorem steady (a b u v q : ℝ) (ha : (100+300)*a=12)
    (hb : (400+200)*b=12) (hu : u=300*a) (hv : v=200*b)
    (hq : q=15*(u-v)) : q=75 := by linarith
#print axioms initial
#print axioms steady
end PhysicsPilot.Range0101_0150.N0130
