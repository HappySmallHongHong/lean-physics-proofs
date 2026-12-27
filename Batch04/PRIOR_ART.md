# Batch 04 source and bounded public prior-art checks

## contest: SOURCE_SCREEN.md
# Physics Batch04: ten independent contest-model formalizations
All source problems are from the official public AAPT 2024 PhysicsBowl examination archive. Exam:
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf
Official answers: https://www.aapt.org/Programs/PhysicsBowl/upload/2024-Answers-solutions_v2.pdf
Archive: https://aapt.org/Programs/PhysicsBowl/printexams.cfm

The following are paraphrases/conditional mathematical models, not reproductions of question text and not empirical proofs of physical laws. All quantities use SI where relevant. Model equations are explicit assumptions, not Lean axioms.

| Module | Exam PDF page; answer | Scope and result |
|---|---|---|
| PB2024Q12 | 4, C | Ideal free fall from rest (16m, g=10) with 0.20s minimum warning; proves minimum condition and height bracket. Closest 3.37m choice, though exact ideal value about 3.3777m. |
| PB2024Q17 | 5, B | Horizontal log drag with 500 N weight, 30° upward pull, static coefficient .5; proves threshold is minimum and gives exact 1000/(2√3+1), about224N. |
| PB2024Q18 | 5, D | Ideal acoustic tube end conditions and odd-index closed/open modes; proves unique listed frequency1080Hz from432Hz open/open fundamental. |
| PB2024Q22 | 6, A | Civilian cycling, 80kg,120m gain,6° slope,4.9m advance/revolution,0.34m pedal diameter, ideal work balance; derives 196000 sin(π/30)/(17π), bracket380–385N. |
| PB2024Q25 | 6, B | Ideal Atwood (massless frictionless pulley, same tension per source solution),5 and7kg; exact a=5/3, tension175/3N. Official 58.4N comes from rounded a; nearest choice, not exact rounded tension. |
| PB2024Q31 | 7, C | Steady planar Fourier model with specified material conductivity, wall area and thickness, 10K difference; 500W, doubled thickness halves transfer. |
| PB2024Q33 | 7, C | Civilian motorsport ideal kinematics, two successive uniform acceleration phases specified; v²=9398, 96.85<v<96.95 m/s. |
| PB2024Q38 | 8, B | Two same-direction uniform acceleration trajectories with initial speeds 2u,u and accelerations a,2a; equal final speeds at positive time; d₂/d₁=4/5. |
| PB2024Q48 | 11, A | Merged ideal spherical conducting liquid drops, conservation of volume and charge; radius and potential brackets validate0.0143V. |
| PB2024Q50 | 11, A | Abstract deterministic exponential mean population; exact post-addition time τ log(1+exp(-1)), nearest listed choice0.313τ. Not a claim about exact stochastic counts. |

## Bounded public prior-art search, 2026-12-27
Exact source identifiers plus distinct problem data and target formula searched on public web alongside Lean, formalization, GitHub: "PhysicsBowl 2024" with pelican/fish; log/500/friction; 432/resonance; cyclist/pedal; Atwood/58.4; wall/500W; dragster/96.9; 4:5/acceleration; droplet/0.0143; decay/0.313. Ordinary exam reproductions appeared, not exact Lean theorems. The search cannot establish worldwide novelty. Primary source URLs used for all correspondence above.
Full local reproducible fingerprint scan in screen.py and PUBLIC_SCREEN_RAW.txt against canonical 140214 Workbook+Plus records, LeanPhysBench_v0 200, FormalPhysics 200, Mathlib, miniF2F, ProofNet, compfiles, prior math 1162, prior physics49, plus pinned public physics repos below. No precise hits. One broad Q38 hit PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/BinaryStar.lean concerns orbital two-body motion, not two constant-acceleration trajectories with given ratios. Supporting general mathematics/physical laws are not claimed novel. Results reflect finite textual screening, not semantic exhaustive proof search.

Pinned sources:
- Physlib 2fd49f9c6e67515d2f5cb3c760a4374ffb4fd429 https://github.com/leanprover-community/physlib
- Lean4PHYS cae90192085dda428a47af46766f7c738d9624f2 https://github.com/ShirleyLIYuxin/Lean4PHYS
- FormalScience 89b1e0ee60a346039107279dd109d00dfe8e8252 https://github.com/jmeadows17/formal-science
- QuantumLean-Bench dac8c9da3ccdbb0319b8e9dc76b94c11f7dcf39b https://github.com/lean-dojo/QuantumLean-Bench

Conservative exclusions: Q23 rolling comparison (strong overlap with prior PB2025Q11), Q35 parallel branch current (prior PB2026Q32), Q36 floating equilibrium (prior buoyancy/erratum), Q13 collision (prior equal-mass collision model), Q41 horizontal tension (prior). Q37 is a separate local source correction, not included among main ten.


---

## errata_number: CORRECTION.md
# Local independently checked source correction (not an official erratum)
2024 AAPT PhysicsBowl Q37, original exam PDF p.8:
https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=8
Official worked answer PDF p.4:
https://www.aapt.org/Programs/PhysicsBowl/upload/2024-Answers-solutions_v2.pdf#page=4

Both source PDFs were visually checked. The official response selects A, which prints sqrt(T L sinθ / m); the worked solution correctly states r=L sinθ and a_c=v²/r=T sinθ/m but then makes the same omission. With 0<sinθ<1, positive m,L,T, and nonnegative speed, those equations entail v²=T L sin²θ/m, hence v=sinθ sqrt(TL/m). The printed A is strictly larger under these conditions. This is a mathematical correction conditional on the source ideal model; no claim about a new physical law. The source's A cannot be a generic identity and no other printed formula has the requisite correct dependence on θ. We do not substitute a different answer choice.
Public search for "PhysicsBowl 2024" with Q37/conical pendulum/correction/erratum/sin/tension/answer key located ordinary contest listings but no independent official correction. Corpus fingerprint search includes the erratum; no exact Lean theorem found (bounded, not worldwide novelty).
This file is separate from and not counted in ten main contest proofs. Strict compilation output verify.log.


---

## journal: MANIFEST.md
# Physics Batch04, journal group: ten independent verified ideal-model deductions

Checked 2026-12-27. The source equations are explicitly encoded as idealized
physical models, not derived from universal physical axioms or claimed
experimental validity. All subjects are civilian measurement, thermal/fluid
science, renewable energy and building comfort.

| Module | Exact primary publication and location | Verified result |
|---|---|---|
| CapillaryPressureResolution | *An Easy Method for Pressure Measurement in Microchannels Using Trapped Air Compression in a One-End-Sealed Capillary*, Micromachines 11(10) (2020) 914, [Eq.(28)–(30), §5.4](https://www.mdpi.com/2072-666X/11/10/914), DOI [10.3390/mi11100914](https://doi.org/10.3390/mi11100914). | Ideal corrected pressure model p=Kh/(L−h), exact inverse h=Lp/(K+p) on positive model domain, exact finite readout increment K L δ/[(L−h−δ)(L−h)] (source δ=0.5 mm), strictly increasing resolution increment. Source K=100.79 kPa. `inverse_height`, `increment`, `resolution_increases`. |
| CoaxialEllipticFlow | R. Rodriguez-Trujillo, Y.-H. Kim-Im, A. Hernandez-Machado, *Controlling Shapes in a Coaxial Flow Focusing Microfluidic Device: Experiments and Theory*, Micromachines 11(1) (2020) 85, [Eq.(1)–(3), §3.1](https://www.mdpi.com/2072-666x/11/1/85), DOI [10.3390/mi11010085](https://doi.org/10.3390/mi11010085). | Equal modeled laminar pressure drops of elliptical inner flow and square total flow imply exactly f=x³y/(1+(x/y)²)=(64X⁴/(28.3π))(Qi/Qt). Fourth-power scaling, unique positive diameter for fixed aspect ratio. Same viscosity, positive dimensions and total flow, source 28.3 model. `pressure_match_iff`, `shape_scale`, `fixed_aspect_unique`. |
| CrossCounterNTU | *Design optimization of cross-counter flow compact heat exchanger for energy recovery ventilator*, Int. J. Air-Conditioning and Refrigeration (2022), [Eq.(10)–(13)](https://link.springer.com/article/10.1007/s44189-022-00016-2), DOI [10.1007/s44189-022-00016-2](https://doi.org/10.1007/s44189-022-00016-2). | Equal-capacity source empirical unmixed cross-flow ε=1−exp(N^.22(exp(−N^.78)−1)) strictly increases and lies in (0,1), separate from exact counterflow ε=N/(1+N). Counterflow outlet gap and threshold N>1 given hot inlet exceeds cold. `cross_bounds`, `cross_strict_increase`, `counter_bounds`, `outlet_gap`, `outlet_crossing`. |
| FlowBalancedManifold | *Scaling microfluidic throughput with flow-balanced manifolds to simply control devices with multiple inlets and outlets*, Biomicrofluidics 16(3) (2022), [Eq.(1)–(3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC9118023/), DOI [10.1063/5.0080510](https://doi.org/10.1063/5.0080510). | Source high-aspect ratio approximate rectangular resistance R=12μL/(h³w(1−0.63h/w)), common positive height h. Matching resistance iff width w₁=0.63h(1−L₁/L₂)+w₂L₁/L₂; under matched pressure drop yields equal modeled flow. `resistance_reduced`, `balanced_width_iff`, `balanced_flow`. |
| IdealSolarCellFillFactor | *Perovskite/Silicon Tandem Solar Cells: From Detailed Balance Limit Calculations to Photon Management*, Nano-Micro Letters 11 (2019) 58, [Eq.(3),(4), fill factor definition](https://link.springer.com/article/10.1007/s40820-019-0287-8), [PDF p.4](https://link.springer.com/content/pdf/10.1007/s40820-019-0287-8.pdf#page=4). | Ideal diode output-current convention Jout=Jsc−J0(exp(V/a)−1), a=kT/q>0. Derive exact V_oc=a log(1+Jsc/J0), unique zero and strict pointwise power bound. Continuous maximum attained on [0,V_oc], positive interior point and strict 0<FF<1, not an assumed bound on Pmax. `maximum_fill_factor`, `voc_positive`, `open_circuit`, `current_decreases`, `physical_power_bounds`, `positive_interior_power`. |
| MathurProstheticThermalLog | N. Mathur, I. Glesk, A. Buis, *Thermal time constant: optimising the skin temperature predictive modelling in lower limb prostheses using Gaussian processes*, Healthcare Technology Letters 3(2) (2016) 98–104, [Eq.(8),(9), author-institution PDF page 3](https://strathprints.strath.ac.uk/55367/1/Mathur_Glesk_Buis_IETHTL2016_thermal_time_constant_optimizing_the_skin_temperature_predictive_modelling.pdf#page=3), DOI [10.1049/htl.2015.0023](https://doi.org/10.1049/htl.2015.0023). | Ideal first-order positive thermal-response magnitude x(t)=x0 exp(−t/τ), exact log transformation and finite-sample slope −1/τ; identifiability of positive τ from two ordered time samples by ratio of logarithmic differences. Source equation is correct; accompanying prose error recorded separately. Not patient temperature/ML accuracy claim. `log_response`, `logarithmic_slope`, `identify_tau`. |
| RooftopRadiativeEquilibrium | *Temperature-adaptive rooftop covering with synergetic modulation of solar and thermal radiation for maximal energy saving*, iScience (2023), [Eqs.(1)–(3),(9),(10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC10404751/); [publisher](https://www.sciencedirect.com/science/article/pii/S2589004223014657). | Adiabatic source radiation balance AI=εσ(T⁴−Tsky⁴) (absolute temperatures), affine area-fraction absorptance/emissivity. Construct unique nonnegative equilibrium via nested square roots; increasing cooling area fraction lowers equilibrium temperature whenever Ac·εh<Ah·εc, with positive irradiation/emissivity and physical ratios. `equilibrium_unique`, `mixture_cooling_order`. |
| RTDQuadraticCalibration | *In Situ Evaluation of the Self-Heating Effect in Resistance Temperature Sensors*, Sensors 25(11) (2025) 3374, [Eqs.(1),(2), §3.1](https://www.mdpi.com/1424-8220/25/11/3374), DOI [10.3390/s25113374](https://doi.org/10.3390/s25113374). | Positive-range platinum RTD calibration R=R0(1+AT+BT²), exact specified square-root inverse on physical monotone branch A+2BT≥0, strict monotonicity below the vertex for B<0. Source IEC coefficients A=3.9083·10⁻³, B=−5.775·10⁻⁷ yield nonnegative branch derivative for 0–850°C. `calibration_inverse`, `calibration_strict`, `standard_range_branch`. |
| SolarCollectorRemovalBound | *A Parametric Study of a Solar-Assisted House Heating System with a Seasonal Underground Thermal Energy Storage Tank*, Sustainability 12(20) (2020) 8686, [Eq.(1),(2), PDF p.6](https://www.mdpi.com/2071-1050/12/20/8686/pdf?version=1603184449#page=6), DOI [10.3390/su12208686](https://doi.org/10.3390/su12208686). | Source evacuated-tube collector removal factor F_R=C/(AU)(1−exp(−AUF′/C)), C=ṁcp. Positive coefficients imply 0<F_R<F′, and useful heat gain strictly lies between 0 and A F′ times positive source gain bracket. `removal_bounds`, `useful_gain_bound`. |
| ThickWallCompliantFlow | *Theory of the flow-induced deformation of shallow compliant microchannels with thick walls*, Proceedings of the Royal Society A (2019), [Eq.(4.5), §4](https://pmc.ncbi.nlm.nih.gov/articles/PMC6894534/). | Source leading-order quartic q=C p(1+S1κp+S2κ²p²+S3κ³p³), C=wh0³/(12μl), κ=w/(Ebar h0), positive compliance coefficients. Strict monotonic pressure dependence; exact κ=0 rigid limit; strictly increased flow for a fixed positive pressure, lower required positive pressure at matched flow. `flow_increases`, `rigid_limit`, `compliant_gain`, `matched_flow_pressure_reduction`. |

## Prior-art search

Screened by source-identifying natural/formal keywords and formula characteristics
(with exact dates), primary paper titles and Lean/Lean theorem/formalization/
Physlib/GitHub, including specific formulas and source-specific model terms.
No matching prior published Lean proof or unfinished exact target located,
subject to this bounded search rather than universal priority.

- Local complete canonical Workbook+Plus 140214 records and Mathlib 6305 source
  files; current math baseline 1162 and physics baseline 50 Lean modules/files
  (44 main + 5 errata + support module), and miniF2F, ProofNet, Compfiles.
- Pinned Physlib/QuantumInfo/PhyslibAlpha 1979 Lean files, Lean4PHYS 30 Lean and
  LeanPhysBench 200 records, FormalScience FormalPhysics 200 records, and
  QuantumLean-Bench 10 Lean files (pinned references from project's PRIOR_ART).
- Full extra Englib repo commit
  [6422d04391face52323d3e211e4766f60bc4eeef](https://github.com/englib-community/Englib/tree/6422d04391face52323d3e211e4766f60bc4eeef),
  1995 Lean modules (newly identified by web search). Exact query outputs
  `research/screen.log`, `research/screen_englib.log`; patterns in corresponding
  scripts. RTD numeric hits in Workbook theorem IDs and unrelated numeric
  quantities; an Englib NASA gas coefficient numerical hit unrelated to
  temperature sensor. Inspected source modules explicitly:
  - Englib Electronics/SolarCell: fillFactor_le_one assumes Pmax≤Voc Isc;
    our exact ideal-diode model derives strict attained bound and a positive
    interior witness. Electronics/Diode proves nonilluminated diode monotonic;
    our current decrease is auxiliary, not counted separately. Electrical/
    Power/Photovoltaic.voc is *linear empirical temperature* coefficient,
    not an ideal-diode open-circuit formula.
  - Englib FluidThermal/Heat/HeatExchanger: general differential balance,
    constant-gap equal differences and log-mean temperature difference
    are related; source-specific empirical unmixed crossflow .22/.78
    expression and monotonicity not stated or subsumed. Counterflow gap
    part is included as related supporting analysis, not independent count.
  - Englib FluidThermal/Fluid/Microchannel encodes circular Poiseuille
    resistance with radius⁴ scaling, not high-aspect rectangular 0.63
    correction, coaxial ellipse/square coefficient relation, trapped-air
    finite resolution or quartic compliant model.
  - Englib FluidThermal/Heat/Radiation encodes fourth-power net radiation
    sign, not equilibrium existence and ratio-ordering under temperature-
    adaptive affine mixtures. Chemical/FirstOrder gives step response
    monotonic and time-constant 63% bound, not source-specific log-slope
    temperature-response identification. Control/Myoelectric incidental
    prosthetic hand control, unrelated.
  - Project previous ideal capacitor, heat-engine, thermal fin, PCM,
    aperture, camera, lens, biological microscopy, and prior fluid
    contest source models are distinct.

No claim that established engineering equations themselves are newly
discovered. These are independent Lean deductions from the specified
published models. No prior source code or article text copied; downloaded
archives and rendered article pages are local research only.

## Verification

All ten top-level Lean files compiled with actual pinned Lean4.19 and
Mathlib, `lake env lean -DwarningAsError=true`. Final paired logs carry
`#print axioms` for model theorems. All exit 0; standard axioms only
(propext, Classical.choice, Quot.sound). No local sorry/admit/native_decide
or custom global axiom. Every physical scope/assumption explicitly described.
Hashes in SHA256SUMS. The separate source-local corrected prose result in
journal_errata is not counted as an eleventh journal proposition.


---

## journal_errata: ERRATA.md
# Source-local prose error: thermal response slope (not counted)

N. Mathur, I. Glesk, A. Buis, *Thermal time constant: optimising the skin
temperature predictive modelling in lower limb prostheses using Gaussian
processes*, Healthcare Technology Letters 3(2) (2016), 98–104,
DOI [10.1049/htl.2015.0023](https://doi.org/10.1049/htl.2015.0023).
Actual author-institution PDF [page 3, Eq.(8),(9) and following paragraph](https://strathprints.strath.ac.uk/55367/1/Mathur_Glesk_Buis_IETHTL2016_thermal_time_constant_optimizing_the_skin_temperature_predictive_modelling.pdf#page=3)
was downloaded and visually inspected on 2026-12-27.

The displayed formula `ln(x(t)) = ln(x(0)) − t/τ` is correct. The prose
immediately below says the slope is the time constant. For an actual
plot of log(response) against time, the slope s is −1/τ (negative for
positive τ), not τ. Conversely τ=−1/s. For τ=2 and sample times 0 and 1,
the slope is −1/2, not 2. In fact the equality is impossible for any
positive τ. No inference about the correctness of their experimental
reported numerical thermal constants or clinical results is made.

The correction is independently formalized in
`MathurThermalSlopeErratum.lean`: `slope_from_equation9`,
`printed_slope_impossible`, `concrete_counterexample`. Separate from
the ten main models, no priority or author-acknowledged correction is
claimed.


### Independent reviewer supplemental prior-art and scope screen
- [Englib RTD](https://github.com/englib-community/Englib/blob/6422d04391face52323d3e211e4766f60bc4eeef/Englib/OtherEngineering/Rtd.lean) formalizes a linear resistance/temperature law and its linear inverse/monotonicity. The Sensors 2025 source target is the separate quadratic positive-temperature calibration inverse with a nonzero negative quadratic coefficient. The linear result is related, not counted.
- RooftopRadiativeEquilibrium is scoped to the primary source's radiation-only optical identification equilibrium (Eq. 1–3 and affine mixture Eq. 9–10); the later building calculation's convection-inclusive approximation (Eq. 11–12) is not claimed.
