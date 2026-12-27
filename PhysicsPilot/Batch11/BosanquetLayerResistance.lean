import Mathlib.Tactic
/-! Membranes9(10)125 Eq2,4,5. Single water-vapor layer, positive molecular
diffusivity D, Knudsen proportionality K times pore diameter d; positive
porosity eps, tortuosity tau, thickness delta. Algebraic resistance identity
at fixed average conditions; do not simulate or validate a membrane. -/
namespace PhysicsBatch11.BosanquetLayerResistance
noncomputable def deq (D K d : ℝ) := D*(K*d)/(D+K*d)
noncomputable def kW (D K d eps tau delta : ℝ) := (eps/tau)*deq D K d/delta
theorem layer (D K d eps tau delta : ℝ) (hD : 0<D) (hK : 0<K) (hd : 0<d)
    (he : 0<eps) (ht : 0<tau) (hdel : 0<delta) :
    0<kW D K d eps tau delta ∧
    1/kW D K d eps tau delta=(tau*delta/eps)*(1/D+1/(K*d)) := by
  have hsum : 0<D+K*d := by positivity
  have hpos : 0<deq D K d := by unfold deq;positivity
  refine ⟨by unfold kW; positivity,?_⟩
  unfold kW deq; field_simp [hD.ne',hK.ne',hd.ne',he.ne',ht.ne',hdel.ne',hsum.ne']; ring
theorem diameter_scale (D K d eps tau delta : ℝ) (hD : 0<D) (hK : 0<K) (hd : 0<d)
    (he : 0<eps) (ht : 0<tau) (hdel : 0<delta) :
    1/kW D K d eps tau delta - 1/kW D K (2*d) eps tau delta=tau*delta/(2*eps*K*d) := by
  rw [(layer D K d eps tau delta hD hK hd he ht hdel).2,
      (layer D K (2*d) eps tau delta hD hK (by positivity) he ht hdel).2]
  field_simp [hD.ne',hK.ne',hd.ne',he.ne']; ring
#print axioms layer
#print axioms diameter_scale
end PhysicsBatch11.BosanquetLayerResistance
