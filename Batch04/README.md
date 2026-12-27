# Batch 04 / 第四批物理形式化

20 new source-specific physical model deductions (10 public contest and 10 research-journal results). Explicit ideal-model assumptions, not empirical proof; no claims of priority. Separate source corrections not counted twice.

## Competition problems / 竞赛题

- [PB2024Q12](../PhysicsPilot/Batch04/PB2024Q12.lean) — Exact threshold and warning-height bracket
- [PB2024Q17](../PhysicsPilot/Batch04/PB2024Q17.lean) — T=1000/(2√3+1), minimum threshold, 223<T<225
- [PB2024Q18](../PhysicsPilot/Batch04/PB2024Q18.lean) — Unique listed mode 1080 Hz
- [PB2024Q22](../PhysicsPilot/Batch04/PB2024Q22.lean) — F=196000 sin(π/30)/(17π), 380<F<385
- [PB2024Q25](../PhysicsPilot/Batch04/PB2024Q25.lean) — a=5/3, T=175/3
- [PB2024Q31](../PhysicsPilot/Batch04/PB2024Q31.lean) — P=500 W, doubling thickness halves P
- [PB2024Q33](../PhysicsPilot/Batch04/PB2024Q33.lean) — v²=9398 and 96.85<v<96.95
- [PB2024Q38](../PhysicsPilot/Batch04/PB2024Q38.lean) — d₂/d₁=4/5
- [PB2024Q48](../PhysicsPilot/Batch04/PB2024Q48.lean) — Radius and potential bracket 0.01425<V<0.01435
- [PB2024Q50](../PhysicsPilot/Batch04/PB2024Q50.lean) — t=τ log(1+exp(-1)), 1/4<t/τ<3/8

## Journal model deductions / 期刊模型

- [CapillaryPressureResolution](../PhysicsPilot/Batch04/CapillaryPressureResolution.lean) — Exact inverse h=Lp/(K+p) and readout-step pressure increment; strictly increasing resolution increment in the calibrated trapped-air model. Eq.(28)–(30).
- [CoaxialEllipticFlow](../PhysicsPilot/Batch04/CoaxialEllipticFlow.lean) — Eq.(1)–(3) elliptical/square equal-pressure matching iff the specified geometry/flow-ratio relation; fourth-power scaling and unique positive diameter at fixed aspect ratio.
- [CrossCounterNTU](../PhysicsPilot/Batch04/CrossCounterNTU.lean) — Equal-capacity empirical crossflow effectiveness strictly increasing and in (0,1); exact counterflow outlet-gap and crossing threshold. Eq.(10)–(13).
- [FlowBalancedManifold](../PhysicsPilot/Batch04/FlowBalancedManifold.lean) — Eq.(1)–(3) resistance matching iff corrected width relation; equal modeled flow under equal pressure drop.
- [IdealSolarCellFillFactor](../PhysicsPilot/Batch04/IdealSolarCellFillFactor.lean) — Exact logarithmic open-circuit voltage, strict output power bound and attained maximum with 0<FF<1 from the model. Eq.(3),(4).
- [MathurProstheticThermalLog](../PhysicsPilot/Batch04/MathurProstheticThermalLog.lean) — Eq.(8),(9) positive exponential response exact logarithmic slope −1/τ and unique positive time constant from two ordered times. No empirical or clinical claim.
- [RooftopRadiativeEquilibrium](../PhysicsPilot/Batch04/RooftopRadiativeEquilibrium.lean) — Source adiabatic fourth-power balance has unique nonnegative equilibrium, area-fraction mixture of absorptance/emissivity yields cooling ordering under explicit optical-ratio condition. Eq.(1)–(3),(9),(10).
- [RTDQuadraticCalibration](../PhysicsPilot/Batch04/RTDQuadraticCalibration.lean) — Exact source square-root inverse and strict branch monotonicity, numeric coefficient branch bound through 850°C. Eq.(1),(2).
- [SolarCollectorRemovalBound](../PhysicsPilot/Batch04/SolarCollectorRemovalBound.lean) — Eq.(1),(2) positive heat-removal factor strictly below ideal collector correction factor; positive useful heat gain bounded above under a positive gain bracket.
- [ThickWallCompliantFlow](../PhysicsPilot/Batch04/ThickWallCompliantFlow.lean) — Eq.(4.5) quartic model strictly increasing in positive pressure; rigid limit and positive compliant flow gain; reduced pressure at fixed flow.

## Independent corrections / 独立勘误

- [PB2024Q37Erratum](../PhysicsPilot/Batch04/PB2024Q37Erratum.lean) — v²=TLs²/m, v=s√(TL/m), v<√(TLs/m) for 0<s<1
- [MathurThermalSlopeErratum](../PhysicsPilot/Batch04/MathurThermalSlopeErratum.lean) — After correct Eq.(9) the published prose calls slope τ; actual slope is −1/τ, never equals positive τ; proof and τ=2 counterexample. Not counted.

[Complete sources and bounded prior-art records](PRIOR_ART.md) · [Strict checks](VERIFICATION.txt) · [Independent review](LIGHT_REVIEW.md)
