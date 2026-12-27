# Physics Batch05: independent contest-model proofs

Official primary exam: https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf
Official worked solution: https://aapt.org/Programs/PhysicsBowl/upload/2023-Answers-with-solutions-2.pdf
Official archive: https://aapt.org/Programs/PhysicsBowl/printexams.cfm

All statements are explicitly conditional mathematical consequences of textbook ideal model equations, not proofs of laws or designs. Source correspondence: numeric data, diagram (Q20) and official answers compared; no reproduction of question prose.

| Module | PDF page/answer | Result |
|---|---|---|
| PB2023Q17 | 5/C | Similar-triangle velocity relation v=Hu/(H-h); source v=10 m/s |
| PB2023Q18 | 5/D | Unique ideal air time1s, entry speed10, water time4s, depth40m |
| PB2023Q20 | 5/B | Exact trig components from diagram; 9.54<a<9.64, nearest9.59m/s² |
| PB2023Q23 | 5/E | Exact T=20001/20000s; lag=86400/20001s in (4.315,4.325) |
| PB2023Q26 | 6/E | Attained maximum 2πfA, source 137.5<vmax<138.5 m/s |
| PB2023Q27 | 6/B | T=10m(3c-1), all c in [1/2,1] satisfy T≤20 iff m≤1, witness |
| PB2023Q29 | 6/D | Mean mass-equivalent reading M=147v/1000 between .825 and .835kg |
| PB2023Q31 | 6/C | v²=(k−1)gr, source v²=150 and 12.2<v<12.3, nearest12.3 |
| PB2023Q39 | 8/D | General partial pressure relation P=p₁V₁/V₂+p₂; source .8atm |
| PB2023Q49 | 10/B | Increasing net reactance, phase angle and inductive reactance; decreasing current implies larger impedance, positive final reactance and lower resistive power |

## Scope and nuance
- Q17 point-light source and similar triangles; positive time, fixed speeds.
- Q18 ideal free-fall and constant speed after water entry; no drag model.
- Q20 exact angles and directions read from visual diagram; rigorous sine/cosine and square-root bounds, not decimal assumptions.
- Q23 assumes small-amplitude pendulum, spherical inverse-square gravity, source solution Earth radius 6.4e6m; exam gives 1s ground period (official working uses 2s, but first-order fractional change and answer unchanged). Exact accrued lag uses real-time 86400s, not approximate cycle count. 
- Q26 harmonic speed phase model; positive f,A; maximum attained at π/2.
- Q27 energy and radial balance under pinned ideal string model; all swing cosine values in [1/2,1], bottom attained; no actual physical load recommendation.
- Q29 steady mean perfectly elastic impacts, negligible pan motion, no particle accumulation; impulse-per-time model, not actual instrument accuracy.
- Q31 ideal apparent weight ratio 1.5 at bottom; 12.3 nearest offered choice; exact sqrt(150) ≈12.247 does not normally round to 12.3 at one decimal.
- Q39 ideal gas, fixed common temperature and rigid final volume; no real handling recommendation.
- Q49 fixed positive AC voltage amplitude, positive R,L,C and frequency. Phase angle is principal arctan(X/R), power proportional I²R. Frequency increase with decreasing current forces final net reactance positive, not necessarily initial; more positive phase is explicit. 

## Public prior-art bounded search (2026-12-27)
Public web query contours: '"PhysicsBowl 2023" "streetlight" "Lean"'; 'pond "40 m" Lean'; '"22.75" force Lean theorem'; 'pendulum "4.32" Lean'; '"138" vibration Lean theorem'; '"441" balance Lean'; '"Wild Thing" Lean theorem'; 'pendulum "20 N" Lean'; 'oxygen nitrogen Lean theorem'; '"more capacitive" Lean RLC'; separate Q33 correction queries. Results ordinary source/solutions, no exact public Lean matches located. Use finite-text screening, not worldwide novelty assertion.

Complete reproducible textual fingerprint scan: fingerprint screening (full canonical LeanWorkbook+Plus 140214, math baseline1162, physics baseline71 @9bee029121af283d8802abef809150298ec055f1, Mathlib, miniF2F, ProofNet, compfiles, LeanPhysBench and FormalPhysics 200 each, public physics repos below). Q17 Workbook16737 and Plus17787 use a different lamp-height problem with 6.5m shadow/20m length and no time/rate. Englib Tests/EverydayModels hit unrelated numerical certificates (no Q20 force-vector diagram); NASA gas data hit unrelated coefficients/species table (no Q29 impact reading, no Q39 mixture pressures); Mathlib Pi.Bounds is generic numeric support. Also inspected Englib RLC files: waveform, transient energy decay, network equations, not the Q49 monotonic regime conclusion under decreasing current. No exact or direct source-specific coverage found. 
Public pinned physics repos:
- Physlib 2fd49f9c6e67515d2f5cb3c760a4374ffb4fd429 https://github.com/leanprover-community/physlib
- Lean4PHYS cae90192085dda428a47af46766f7c738d9624f2 https://github.com/ShirleyLIYuxin/Lean4PHYS
- FormalScience 89b1e0ee60a346039107279dd109d00dfe8e8252 https://github.com/jmeadows17/formal-science
- QuantumLean-Bench dac8c9da3ccdbb0319b8e9dc76b94c11f7dcf39b https://github.com/lean-dojo/QuantumLean-Bench
- Englib 6422d04391face52323d3e211e4766f60bc4eeef https://github.com/englib-community/Englib (2169 Lean files)

Conservative exclusions: Q11 buoyancy; Q21 friction incline; Q35 resistor network; Q38 spring ramp; Q46 wheel torque; Q40 symmetric electric fields (related earlier cancellation); Q19 free-fall generic (prior); Q10 spring calibration (reserve omitted). Avoided rocket, explosive, military/weapon-related questions and dual-use design. Q33 taken out of counted ten and supplied solely as a separate local correction.

Verification: each locked module independently compiled with pinned Lean4.19 and Mathlib using lake env lean -DwarningAsError=true, local logs and #print axioms; no sorry/admit/native_decide/global custom axiom. SHA256 recorded in VERIFICATION.txt. 


# Physics Batch 05 — journal-model group (10 main modules)

2026-12-27 UTC. Independently authored Lean 4.19.0 statements and proofs from published model equations, not experimental verification, systems design, or a claim that we discovered a new physical law. All are civilian measurement, water/food, thermal, building-acoustics, or optoelectronic model deductions. No existing Lean proof copied. Each module was strictly compiled twice (first diagnostics then corrected source); final individual exit status was 0 and all 31 audited substantive theorems report only `propext`, `Classical.choice`, `Quot.sound`. Separate source-local GAB erratum is not counted as a main module.

## Source and formal scope

| Module | Primary publication and exact location | Formal result and assumptions |
|---|---|---|
| FBGTemperatureCompensation | *Embedded Fiber Bragg Grating Sensors for Monitoring Temperature and Thermo-Elastic Deformations in a Carbon Fiber Optical Bench*, Sensors 23 (2023) 6499, doi:10.3390/s23146499, §2.1.2, Eqs. (7)–(9) [publisher](https://www.mdpi.com/1424-8220/23/14/6499) | Normalized measuring-channel shift = k(e+aT)+bT, reference unloaded shift = (ka+b)T; exact common-temperature mechanical strain recovery; exact additive mismatch error (ka+b)(Tm−Tc)/k; both strain and common temperature identifiable when k, wavelengths and ka+b nonzero. Fixed sensitivities, not a wide-temperature empirical calibration. |
| GABMoistureIsotherm | Jin, Zhang and Mujumdar, *A High-Efficiency Radio-Frequency-Assisted Hot-Air Drying Method for the Production of Restructured Bitter Melon and Apple Chips*, Foods 13 (2024) 197, §2.15 p.9 Eq. (16), doi:10.3390/foods13020197 [publisher](https://www.mdpi.com/2304-8158/13/2/197) | GAB moisture MCKa/((1−Ka)(1−Ka+CKa)) strictly increases on the positive denominator branch 0≤Ka<Kb<1 with M,C,K positive; denominator positive, zero water activity gives zero modeled moisture. Mathematical branch statement, not assertion of validity at arbitrary humidity. Eq. (17) and subsequent recovery are treated separately. |
| HamiltonCrosserConductivity | *Investigation on the Thermal Conductivity of Mineral Oil-Based Alumina/Aluminum Nitride Nanofluids*, Materials 12 (2019) 4217, Eq. (3) p.5, doi:10.3390/ma12244217 [publisher](https://www.mdpi.com/1996-1944/12/24/4217) | Relative conductivity = [p+(n−1)f−(n−1)x(f−p)]/[p+(n−1)f+x(f−p)]. Positive denominator, strictly increasing particulate volume fraction for p>f>0 and n>1, algebraic endpoints 1 and p/f. Source shape factor n=3/sphericity satisfies n>1; endpoint x=1 algebraic only, not a validated concentrated-suspension prediction. |
| IsotropicSkyGroundTilt | *Prediction of Global Solar Irradiance on Parallel Rows of Tilted Surfaces Including the Effect of Direct and Anisotropic Diffuse Shading*, Energies 17 (2024) 3444, Eqs. (1),(4)–(7), doi:10.3390/en17143444 [publisher](https://www.mdpi.com/1996-1073/17/14/3444) | Unobstructed Liu–Jordan isotropic nondirect contribution DIF(1+cos β)/2 + ρGHI(1−cos β)/2, complementary view factors; bounded between diffuse and albedo-scaled horizontal irradiance; exact change proportional to difference of cosines; angle-independence iff DIF=ρGHI. Direct beam and shading deliberately not modeled; not an assertion about total irradiance. |
| MFIUFCakeFiltration | *Calibrating and Validating the MFI-UF Method to Measure Particulate Fouling in Reverse Osmosis*, Membranes 13 (2023) 535, §2 Eqs. (1)–(6), doi:10.3390/membranes13050535 [publisher](https://www.mdpi.com/2077-0375/13/5/535) | In linear cake/gel phase pressure JηRm+J²ηIt, two ordered samples recover I; combine I=αC, α=180(1−ε)/(ρd²ε³) and MFI=η₀I/(2P₀A₀²) to obtain Eq. (6); exact concentration identifiability for fixed positive properties, 0<ε<1. No inference for compression, pore blocking, or changing particle/solution properties. |
| NTCBetaCalibration | *Multi-Channel Virtual Instrument for Measuring Temperature—A Case Study*, Electronics 12 (2023) 2188, Eqs. (3),(6), doi:10.3390/electronics12102188 [publisher](https://www.mdpi.com/2079-9292/12/10/2188) | Constant β model R=R0 exp(β(1/T−1/T0)), strict decreasing resistance for positive absolute temperatures and positive β; log ratio cancels baseline; exact two-point β recovery. No claim about arbitrary range or higher-order Steinhart–Hart model. |
| PassiveAcousticAbsorption | *Design of Multiple Parallel-Arranged Perforated Panel Absorbers for Low Frequency Sound Absorption*, Materials 12 (2019) 2099, Eq. (8), doi:10.3390/ma12132099 [publisher](https://www.mdpi.com/1996-1944/12/13/2099) | Real/imaginary normalized impedance components r,x yield α=4r/((1+r)²+x²), passivity r≥0 implies [0,1] bounds; exact shortfall ((r−1)²+x²)/den; unity iff r=1,x=0. Abstract ordinary environmental acoustic energy fraction, no structural or device optimization. |
| PhotodetectorShotNoise | *Emerging Schemes for Advancing 2D Material Photoconductive-Type Photodetectors*, Materials 16 (2023) 7372, §2.3 unnumbered D* shot-noise equation p.3, doi:10.3390/ma16237372 [publisher](https://pmc.ncbi.nlm.nih.gov/articles/PMC10707280/) | D*=R√A/√(2e I_dark). If I_dark=jA (uniform fixed dark current density), D*=R/√(2ej) independent of area; exact square and strict decrease with density at positive fixed R and e. Civilian optical sensor figure of merit only; excludes other noise sources and no device recipe. |
| QCMDensityViscosity | Horst, Katzourakis, Mei, de Beer, *Design and validation of a low-cost open-source impedance based quartz crystal microbalance for electrochemical research*, HardwareX 12 (2022) e00374, Eq. (2), doi:10.1016/j.ohx.2022.e00374 [open article](https://pmc.ncbi.nlm.nih.gov/articles/PMC9672453/) | Kanazawa–Gordon shift −f0√f0√(ηρ/(πρqGq)); f0√f0 equals f0^(3/2) at positive f0. Equal shift iff equal viscosity–density product, with fixed positive quartz properties and nonnegative products. Positive scaling η→cη,ρ→ρ/c (c≠1) gives distinct indistinguishable pair. Not a generic resonant added-mass model. |
| SternVolmerWineOxygen | Trivellin et al., *Study and Development of a Fluorescence Based Sensor System for Monitoring Oxygen in Wine Production: The WOW Project*, Sensors 18 (2018) 1130, §4.1 Eq. (12), doi:10.3390/s18041130 [publisher](https://www.mdpi.com/1424-8220/18/4/1130) | τ0/τ=1+Ksv c; positive τ0,Ksv, nonnegative oxygen concentration, exact inverse, strict decrease of lifetime, two-point calibrated Ksv from normalized lifetime ratios. Fixed pressure, medium and other calibration variables; not a claim about all quenching regimes. |

## Bounded prior-art review

- Existing published Physics B04 catalogue (64 main + 7 independent corrections; support file(s) included in recursive scan) and mathematical baseline 1162 modules scanned. Prior batches have solar thermal balance, RTD quadratic calibration, thermal time-constant logarithms, flow resistance, camera SNR and canonical mechanics exercises, but not these ten source-specific targets; related general methods are not novel claims.
- Local screening recorded model names, source vocabulary, physical variables/relations, and alternative spellings; full Lean Workbook/Plus 140214 records, FormalPhysics 200, LeanPhysBench200, Physlib/QuantumInfo/PhyslibAlpha1979, Lean4PHYS30, QuantumLean-Bench10, Mathlib6305, miniF2F492, Compfiles683, ProofNet131, and Englib snapshot including tests checked.
- Englib public repository `englib-community/Englib`, commit `6422d04391face52323d3e211e4766f60bc4eeef` (2169 .lean files including tests and peripheral modules), inspection of matches:
  - Bragg diffraction/crystal size modules are not optical fiber strain/temperature two-channel estimation.
  - Cert/Nanotechnology/MassSensor and underlying Defs concern stiff-resonator added mass with inverse squared frequencies, not Kanazawa–Gordon liquid viscosity-density product.
  - Cert/Biomedical/Echo and Biomedical/Imaging concern real acoustic impedance at a two-material interface with transmission complement, a related zero-reactance case, not general two-component absorption or exact complex-reactance shortfall. Cert/Building/Reverberation concerns room-decay model, not this surface absorption equation.
  - EnvironmentalBiotech/Langmuir concerns single-site uptake q_m KC/(1+KC), not GAB multilayer isotherm with two denominator factors.
  - Wheatstone pressure-bridge candidate was excluded due to concrete public Wheatstone/Sensor modules (not counted); unrelated MHD pump candidate excluded rather than formalized. 
- Public web queries on 2026-12-27 combined exact model names and alternative terminology with “Lean theorem prover”, “Lean4”, “formalization”, “mathlib”, “Physlib”, “Englib”, GitHub and Trough/ATLAS site queries. Public Stern–Volmer MATLAB/Python fitting scripts and NTC Arduino calibration code are not Lean declarations; no matching exact Lean theorem located. This is finite indexed/corpus screening, not a universal priority claim. Standard algebra lemmas (field arithmetic, monotonicity, sqrt/log identities) are intentionally used.
- Primary formulas individually checked against article HTML/PDF excerpt. Scope re-evaluated for all hypotheses and conclusions. No source PDF or figure included among deliverables. Separate GAB erratum based on visually checked original p.9.

## Verification

Lean 4.19.0 / pinned Mathlib dependency from existing project. Each final file was tested directly, independent of a generated root file:
```
lake env lean -DwarningAsError=true /absolute/path/to/Module.lean
```
All ten exit 0; logs and SHA256 list preserved in VERIFICATION.txt. All theorem proofs genuine, no admitted steps, no native computation axiom, no custom global axiom. Original proof statements independent of external third-party Lean source.


# Independent local source correction
Official archived 2023 AAPT PhysicsBowl Q33, exam PDF p.7:
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=7
Official worked solution PDF p.3:
https://aapt.org/Programs/PhysicsBowl/upload/2023-Answers-with-solutions-2.pdf#page=3

Exam rendered visually: all three digits in “104 kW” on the same baseline, not a superscript. Answer page rendered visually: I=10^7W/10^5V=100A, loss2.1×10^5W. Thus it reads the intended input as 10^4kW and selects C. Original printing is inconsistent with official model and choices. In exactly the same ideal mathematical model, literal104kW yields I=1.04A, P_loss=22.7136W, percentage0.02184% (less even than smallest offered2.1%). Intended exponent10^4kW yields 100A,210000W,2.1%. The Lean file verifies both readings. This is source-local notation correction, no new physical-law assertion, no real power-network design. It does not count toward ten main proofs.

2026-12-27 public search "PhysicsBowl 2023" "104 kW" correction erratum and "transmission" "10^4" correction located ordinary exam/solution listings, no separate official erratum located. The original official link and alternate linked -2 answer PDF are byte identical. Corpus fingerprint scan in the local screening record includes Q33/erratum; no exact Lean source-local theorem located. No worldwide novelty assertion.


# Source-local GAB linearization and parameter recovery correction — not counted as main

Primary source: Wei Jin, Min Zhang, Arun S. Mujumdar, *A High-Efficiency Radio-Frequency-Assisted Hot-Air Drying Method for the Production of Restructured Bitter Melon and Apple Chips*, Foods **13** (2024), 197. DOI [10.3390/foods13020197](https://doi.org/10.3390/foods13020197), §2.15 p.9, Eq. (16)–(17) and immediately following unnumbered equations. The [publisher HTML](https://www.mdpi.com/2304-8158/13/2/197) and [publisher PDF](https://mdpi-res.com/d_attachment/foods/foods-13-00197/article_deploy/foods-13-00197.pdf?version=1704695781#page=9) agree; the physical PDF page numbered 9 of 27 was rendered and visually checked. Local source PDF SHA-256 a097d3c1973eadd84e6332631bab7761e2cf738892b47f16e53e2e78784560ce. Only mathematical identities and this citation are delivered; no source PDF reproduced.

Write M for monolayer moisture M_m, a for water activity a_w, y for modeled equilibrium moisture M_eq. Positive M,C,K and 0<a<1/K. Valid Eq. (16):
```
y = M C K a / ((1-Ka)(1-Ka+C K a)).
```
Eq. (17) prints a/M on the left, allegedly equal to A a²+B a+D. The subsequent text states A K²+B K+D=0, M=1/(B+2AK), C=B/(AK)+2. Under the source's own variable and coefficient ordering, these statements do not follow.

Expanding Eq. (16), the corrected transformation is
```
a/y = A a² + B a + D,
A = -(C−1)K/(M C), B = (C−2)/(M C), D = 1/(M C K).
D K² + B K + A = 0,
M = 1/(B+2D K), C = B/(D K)+2.
```
These are proved for the nonzero physical branch; the root identity has K as a root, not arbitrary choice among quadratic roots. No root-uniqueness claim is needed or made.

Explicit counterexample: M=1,C=2,K=1/2,a=1/2 gives A=−1/4,B=0,D=1. Printed Eq. (17) has left 1/2 and right 15/16; correct a/y=15/16. Printed root expression at K=1/2 equals 15/16, not 0, and printed mass recovery equals −4, not 1. A second valid parameter choice M=1,C=3,K=1/2 gives A=−1/3,B=1/3,D=2/3; printed C recovery equals 0, not 3. 

The four audited theorems certify the corrected identity and recovery formulas plus these two exact counterexamples. This is a local displayed-algebra issue, not evidence of invalid experimental data, incorrect reported fitted values, or author misconduct. No claim about what calculation the actual fitting software used. No publication/contact by this worker.
