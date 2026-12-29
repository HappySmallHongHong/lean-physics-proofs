import Mathlib.Tactic
/-! AAPT 2025 PhysicsBowl Q50, p.12.
https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=12
A monochromatic transmitted sound wave at a stationary water-air interface,
no Doppler shift and phase matching. Frequency in Hz, wavelength m, speed m/s.
Boundary phases measured in cycles: each phase offset minus f*t, with
constant phase difference (phase matching up to a fixed integer/offset).
Use v=f λ for waves and the ordinary-water speed exceeding speed in air
(empirical medium property, as intended in the source). Derive equality of
frequencies from the boundary model and wavelength inequality. -/
namespace PhysicsPilot.Range0001_0050.N0014

theorem stationary_interface (fw fa lw la vw va pw pa c : ℝ)
    (hf : 0<fw) (hphase : ∀ t:ℝ, (pw-fw*t)-(pa-fa*t)=c)
    (hw : vw=fw*lw) (ha : va=fa*la) (hspeed : va<vw) :
    fw=fa ∧ la<lw := by
  have h0 := hphase 0
  have h1 := hphase 1
  simp only [mul_zero,sub_zero] at h0
  simp only [mul_one] at h1
  have H : fw=fa := by linarith
  rw [← H] at ha
  have E : fw*la<fw*lw := by rw [←ha,←hw]; exact hspeed
  exact ⟨H,(mul_lt_mul_left hf).mp E⟩

theorem wavelength_ratio (f lw la : ℝ) (hf : 0<f)
    (hw : 1481=f*lw) (ha : 340=f*la) :
    340*lw=1481*la ∧ la<lw := by
  have hE : f*(340*lw-1481*la)=0 := by nlinarith only [hw,ha,congrArg (fun x:ℝ=>x*340) hw,congrArg (fun x:ℝ=>x*1481) ha]
  have hz := (mul_eq_zero.mp hE).resolve_left (ne_of_gt hf)
  have hl : f*la<f*lw := by linarith
  exact ⟨by linarith,(mul_lt_mul_left hf).mp hl⟩

#print axioms stationary_interface
#print axioms wavelength_ratio
end PhysicsPilot.Range0001_0050.N0014
