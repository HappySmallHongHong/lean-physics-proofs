import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! 2016 Q48 p11. Calorically perfect ideal gas, initial nRT positive,
Cv positive constant, Cp−Cv=R. Five reversible paths in listed order.
Heat added positive. Isothermal doubling nRT ln2; isobaric doubling,
isochoric pressure doubling, adiabatic zero, isobaric halving. -/
namespace PhysicsPilot.Range0151_0200.N0193
theorem comparison (n R T Cv Cp : ℝ) (hn : 0<n) (hR : 0<R) (hT : 0<T)
    (hv : 0<Cv) (hCp : Cp=Cv+R) :
    n*R*T*Real.log 2 < n*Cp*T ∧ n*Cv*T<n*Cp*T ∧
    0<n*Cp*T ∧ -(n*Cp*T/2)<n*Cp*T := by
  have hlog : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (show (0:ℝ)<2 by norm_num) (by norm_num : (2:ℝ)≠1)
    norm_num at h; exact h
  have hp : 0<n*Cp*T := by rw [hCp]; positivity
  have hq : 0<n*R*T := by positivity
  have hr : n*R*T<n*Cp*T := by rw [hCp]; nlinarith [show 0<n*Cv*T by positivity]
  have ha : n*R*T*Real.log 2<n*R*T := by simpa using mul_lt_mul_of_pos_left hlog hq
  exact ⟨lt_trans ha hr,by rw [hCp]; nlinarith, hp,by linarith⟩
#print axioms comparison
end PhysicsPilot.Range0151_0200.N0193
