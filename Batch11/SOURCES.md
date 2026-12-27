# B11 source and exact conditional scope
Baseline QualityAudit full expected284, archive SHA a146a142fea5e6ca21745f382e494de8f6086e6abd6be2959882e585d32afdac; 197 model/correction files from B10. Twenty retained sources individually strictly checked; final integrated status separately recorded. Five rejected candidates described in PRIOR_ART.md.

## 10 school problem contexts
AAPT [2016 exam](https://www.aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2016.pdf) and [official solutions](https://www.aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2016_Solutions.pdf). Original PDF retrieved, relevant diagrams p5,7,9 visually checked. Only source pointers and original formal restatements delivered, not scans.
- PB2016Q07 p3 answers p1 E: ideal cylindrical resistance; radius squared and length scaling.
- PB2016Q16 p4 answers p2 C: initially resting uniform angular acceleration; quarter turn 1s, full turn.
- PB2016Q20 p5 answers p2 E: pivot five/four metres; both shifted inward two metres, net left torque. Proves initial direction, not trajectory until ground.
- PB2016Q34 p8 answers p3–4 C: diagram momentum magnitudes 8,2→5,5, nonzero sign continuity and isolated collinear collision. Under same direction and non-interpenetration after contact, mass order; under added passive collision energy-loss assumption, mass ratio interval plus non-sticking witness.
- PB2016Q31 p7 answers p3 E: identical ideal ohmic bulbs, series1 with branch2+3 in parallel with4, opening 2. Exact drop ratios.
- PB2016Q36 p8 answers p4 B: ideal school straight-track positions with speed caps, global maximum lead at 75/28 s, ~6.85m. No real vehicle control/safety advice.
- PB2016Q37Q38 p9 answers p4 E,D: diagram two to four half-wave lobes, unchanged frequency and line density; ratio tension 1/4, static water buoyancy for cube. Linked source conditions.
- PB2016Q39Q40 p9 answers p5 A,D: CCW 55°, initial leftward speed 17m/s, average acceleration exactly downward 9.8m/s². Exact symbolic relation, conditional rational trig bounds, independent numeric check not a Lean trig enclosure unless proved.
- PB2016Q48 p11 answers p6 B: ideal calorically perfect gas constant Cv>0, Cp=Cv+R; isothermal doubling ln2<1; isobaric and isochoric double T, adiabatic zero, isobaric compression heat signed. Last official comparison B>E already obvious, actual proof compares B>A; source solution uses monatomic capacities, proof general constant capacities only.
- PB2016Q50 p11 answers p6 E: uniform rod inertia about offset L/6, initially almost vertical. Exact speed-squared includes cos(initial tilt); source E obtained only in limiting c=1 model, strict smaller result for finite nonzero tilt. No trajectory or release dynamics claim.

## 10 journal contexts (publisher formulas inspected)
- KastenYoungPressureOptics: [Sustainability13(19)10585](https://www.mdpi.com/2071-1050/13/19/10585) Eq2–3 pressure-adjusted optical air mass and spectral attenuation, fixed solar elevation in degrees with sine converted to radians. Positive optical thickness and pressures; exact log transmission ratio, not atmospheric or instrument validation.
- MagnusDewPointDepression: [Electronics15(18)4151](https://www.mdpi.com/2079-9292/15/18/4151) Eq1–3, natural log RH/100 and T°C coefficients17.62/243.12; positive coefficients generalized within T>−b and 0<h≤1. No mold prediction.
- JurinReferenceContactAngle: [Geotechnics2(3)34](https://www.mdpi.com/2673-7094/2/3/34) Eq18–20 pressure ratio recovery same effective pore, positive reference/test surface tensions. No experiment.
- FabryPerotPlanarTransmission: [Sensors17(8)1748](https://www.mdpi.com/1424-8220/17/8/1748) Eq2 normalized transmission passive plane-wave mirrors, phase factor sin²(δ/2), boundaries only.
- ToppSoilPermittivity: [Sensors20(22)6678](https://www.mdpi.com/1424-8220/20/22/6678) Eq1 exact cubic positive cubic coefficient. Clay deviations stated. Chosen mathematical interval 3≤K≤40 not universal calibration.
- WiedemannFranzSeebeckBounds: [Materials14(24)7567](https://www.mdpi.com/1996-1944/14/24/7567) Eq1–2 and ensuing Lorenz exponential estimate in 1e−8 WΩ/K², S measured in μV/K. Fixed positive electrical conductivity and absolute temperature; bounds for electronic component and residual lattice component. No materials/experimental result.
- PerrinLifetimeSize: [Pharmaceutics14(11)2498](https://www.mdpi.com/1999-4923/14/11/2498) Eq2–3 single spherical rotational correlation time; η viscosity and volume convention consistent with gas constant R. Algebraic inversion, no biological/medical result.
- BosanquetLayerResistance: [Membranes9(10)125](https://www.mdpi.com/2077-0375/9/10/125) Eq2+4 molecular plus Knudsen diffusivity proportional to pore diameter at fixed temperature, porosity/tortuosity/thickness correction. Layer resistance identity.
- GibbsThomsonWoodPores: [Forests12(7)886](https://www.mdpi.com/1999-4907/12/7/886) Eq5–6 constant ~39.6 K nm, positive depression; paper adds 0.6 nm to diameters for nonfreezing layer. Comparison of corrected sizes and ratio after subtracting offset.
- SutherlandCabinTransportRatio: [Energies16(20)7154](https://www.mdpi.com/1996-1073/16/20/7154) Eq5–6 common pow 1.5 normalization with Sλ194 and Sμ115 K; normalized conductivity/viscosity ratio vs reference. Pure positive parameter ratio.

Excluded Chvorinov cylinder scaling because Englib.Manufacturing.Casting.modulus_scale and time_mono provide the already public generic result. Excluded Maxwell–Eucken candidate because special case of earlier HamiltonCrosser, same at n=3. Further prior-art semantic checks pending. All conditional model deductions, not derivations of physical law or statements of global novelty.

Excluded PB2016Q26 because Physlib center-of-mass kinematics already provide substantially more general public proof; excluded PB2016Q49 because Physlib.Relativity.Special.ProperTime defines and proves general straight-segment proper time. Replacement Q34 and Q50 checked with additional scope.

Excluded BET as the 2024 paper Formalizing chemical physics using Lean explicitly reports already formalized BET and Langmuir, DOI 10.1039/d3dd00077j; no claim of novelty for parameter inversion.

Source-local scope clarifications, not independently counted corrections: Perrin Eq3 labels η as density in prose; the rotational-correlation model uses dynamic viscosity and molar volume to be dimensionally consistent with R. Gibbs–Thomson prose says proportional to pore size, while Eqs5–6 explicitly specify inverse dependence; our proof follows the equations. Q48 printed last comparison repeats B>E, while the algebra directly proves B>A alongside other choices with calorically perfect gas assumptions. No source-paper empirical correctness claimed.
