# 物理学科分类 / Browse physics

44 main models; 5 separate correction companions. All verify exact conditional deductions under stated idealized hypotheses, not empirical physical laws. Source paths and hashes stay unchanged. [Full CATALOG](../CATALOG.csv) · [Errata](../ERRATA.md).

- [力学与流体 / Mechanics & fluids](#mechanics-fluids) — 15 files
- [振动与波动 / Oscillations & waves](#waves) — 4 files
- [热学、热力学与传热 / Thermodynamics & heat transfer](#thermodynamics) — 13 files
- [电磁学与电路 / Electromagnetism & circuits](#electromagnetism) — 9 files
- [光学与成像 / Optics & imaging](#optics-imaging) — 7 files
- [测量、误差与数学模型 / Measurement & model uncertainty](#measurement) — 1 files

<a id="mechanics-fluids"></a>

## 力学与流体 / Mechanics & fluids

| Module | Type | Batch | Model scope / 定理范围 | Source |
|---|---|---|---|---|
| [PB2025Q27](../PhysicsPilot/PB2025Q27.lean) | 竞赛 / Contest | Batch 01 | The upward acceleration magnitude is larger; upward time is shorter. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=7) |
| [PB2025Q29](../PhysicsPilot/PB2025Q29.lean) | 竞赛 / Contest | Batch 01 | Momentum and mechanical energy imply v=5 m/s and x=1/3 m; witness. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=7) |
| [PB2025Q36](../PhysicsPilot/PB2025Q36.lean) | 竞赛 / Contest | Batch 01 | Translational fraction I/(I+MR²) from explicit impulses. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=9) |
| [BeattyYoungSymmetricSpringEffectiveMass](../PhysicsPilot/Batch02/BeattyYoungSymmetricSpringEffectiveMass.lean) | 期刊 / Journal | Batch 02 | Exact source checked: affine velocity Xv/L, constant mass/length m/L, kinetic integral over undeformed X, each spring contributes m/3 effective mass; two give M+2m/3. Arbitrary strain energy combined at λ₀±ξ is even, admissibility of both stretches, … | [Source](https://pmc.ncbi.nlm.nih.gov/articles/PMC3413294/) |
| [PB2025Q11](../PhysicsPilot/Batch02/PB2025Q11.lean) | 竞赛 / Contest | Batch 02 | Uniform solid disk m=5 kg, r=0.4 m down 5 m incline at 30°, drop 2.5 m; rest, no dissipation or slip; I=mr²/2, v=rω, energy conservation. General v²=4gh/3, source v=√(100/3) m/s in (5.7,5.8). C=5.7 nearest offered choice, not standard one-decimal rou… | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=4) |
| [PB2025Q20](../PhysicsPilot/Batch02/PB2025Q20.lean) | 竞赛 / Contest | Batch 02 | Ideal level-road circular motion; m=70 kg, r=20 m, g=10 m/s², μ=0.5, v=11 m/s. Static-feasibility predicate explicitly requires nonnegative force mv²/r≤μmg; derive iff v²≤μgr, source v≤10 m/s and 423.5>350 N. A; not actual cycling safety advice. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=6) |
| [PB2025Q08](../PhysicsPilot/Batch03/PB2025Q08.lean) | 竞赛 / Contest | Batch 03 | Uniform stream, strictly positive current smaller than fixed swimming speed. Ground speed squared min/max attained upstream/downstream, unequal speeds; crossing-time lower bound attained at perpendicular swimmer motion. C not true. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=3) |
| [PB2025Q12](../PhysicsPilot/Batch03/PB2025Q12.lean) | 竞赛 / Contest | Batch 03 | Equal-mass elastic collision of pendulum bob with stationary free bob. Momentum and energy classify exchange/no-interaction branches; actual collision excludes unchanged branch; original bob stops and zero potential rise, D. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=4) |
| [PB2026Q08](../PhysicsPilot/Batch03/PB2026Q08.lean) | 竞赛 / Contest | Batch 03 | Scale readings at equal/opposite acceleration; mass cancellation, positive contact, 805/595=23/17, D. | [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=3) |
| [PB2026Q12](../PhysicsPilot/Batch03/PB2026Q12.lean) | 竞赛 / Contest | Batch 03 | Frictionless two blocks massless rope, common acceleration; T=nF/(m+n), threefold mass ratio gives3F/4, C. | [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=4) |
| [PB2026Q30](../PhysicsPilot/Batch03/PB2026Q30.lean) | 竞赛 / Contest | Batch 03 | Isolated rotating skater; decreasing inertia yields increasing positive angular speed/energy at preserved angular momentum; example 5 rad/s, B. | [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=7) |
| [PB2026Q42](../PhysicsPilot/Batch03/PB2026Q42.lean) | 竞赛 / Contest | Batch 03 | Ideal motor/pulley lifting block, no slip, Newton/torque relation and closed form angular acceleration under model; A. | [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=9) |
| [PB2025Q28Erratum](../PhysicsPilot/PB2025Q28Erratum.lean) | 独立勘误 / Correction | Batch 01 | 50% submerged unchanged; buoyant force increases by 10%. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=7) |
| [PB2026Q31Erratum](../PhysicsPilot/Batch03/PB2026Q31Erratum.lean) | 独立勘误 / Correction | Batch 03 | At new floating equilibrium buoyant force equals mg and is unchanged; submerged volume halves. Correct option B unchanged. | [Source](https://aapt.org/Programs/PhysicsBowl/upload/2026-Answers-solutions.pdf#page=2) |
| [PB2026Q49Erratum](../PhysicsPilot/Batch03/PB2026Q49Erratum.lean) | 独立勘误 / Correction | Batch 03 | Sign of pressure difference in ideal narrowing positive-flux flow; official solution already acknowledges the sign error; not a novel correction. | [Source](https://aapt.org/Programs/PhysicsBowl/upload/2026-Answers-solutions.pdf#page=3) |

<a id="waves"></a>

## 振动与波动 / Oscillations & waves

| Module | Type | Batch | Model scope / 定理范围 | Source |
|---|---|---|---|---|
| [PB2025Q34](../PhysicsPilot/PB2025Q34.lean) | 竞赛 / Contest | Batch 01 | Fourfold density halves positive wave speed, doubles mode 4 to 8. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=8) |
| [CastellanosTuningForkModes](../PhysicsPilot/Batch02/CastellanosTuningForkModes.lean) | 期刊 / Journal | Batch 02 | Coupled equations for unequal prongs: m1=b*m, m2=c*m, s1=a*k0+kc, s2=k0/c³+kc, coupling kc. Harmonic ansatz determinant and exact roots correct; no claim of deriving physical oscillator equations or perturbative shift. For stiffnesses outside physica… | [Source](https://arxiv.org/pdf/1003.2607) |
| [PB2025Q50](../PhysicsPilot/Batch02/PB2025Q50.lean) | 竞赛 / Contest | Batch 02 | Stationary water-air interface, monochromatic sound with fixed boundary phase offset (cycles). t=0,1 yield equal frequencies; from v=fλ and empirical ordinary-water speed>air speed conclude λwater>λair (B). Solution example 1481 and 340 m/s, verify w… | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=12) |
| [PB2026Q44](../PhysicsPilot/Batch03/PB2026Q44.lean) | 竞赛 / Contest | Batch 03 | Ideal spring and small-angle pendulum same Earth period; given g Earth10 and Moon1.6, lunar pendulum period factor5/2 and fewer cycles/min, C&D. | [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=10) |

<a id="thermodynamics"></a>

## 热学、热力学与传热 / Thermodynamics & heat transfer

| Module | Type | Batch | Model scope / 定理范围 | Source |
|---|---|---|---|---|
| [ApertetNortonLoadOptimum](../PhysicsPilot/Batch02/ApertetNortonLoadOptimum.lean) | 期刊 / Journal | Batch 02 | Fixed thermal flux yields load dependence m/(m+1+ZT)² with positive prefactor, maximum load ratio 1+ZT; temperature-fixed model has m/(m+1)². Model assumptions made explicit; no real-device maximum outside approximations. | [Source](https://arxiv.org/pdf/1409.0101) |
| [BrandnerOnsagerEfficiency](../PhysicsPilot/Batch02/BrandnerOnsagerEfficiency.lean) | 期刊 / Journal | Batch 02 | Correct normalized efficiency with positive diagonal and positive off-diagonal coefficients, ad>bc, generating-load interval. Substitution r=√(1−bc/ad) converts sqrt(y+1) formula. The restricted sign regime is valid but not full coefficient-admissibi… | [Source](https://arxiv.org/pdf/1501.01224) |
| [JohalFiniteSystemWorkComparison](../PhysicsPilot/Batch02/JohalFiniteSystemWorkComparison.lean) | 期刊 / Journal | Batch 02 | M=(U+−U−)/(S+−S−), D=S+−S−>0, W± and η± formulas exact; three regimes match Table I. Algebraic extension beyond physical M∈(L,H) is harmless, provided claims are restricted to model. No derivation of convex energy law or calculus from physics axioms. | [Source](https://arxiv.org/pdf/1601.07035) |
| [JohalGoldenThermalEquality](../PhysicsPilot/Batch02/JohalGoldenThermalEquality.lean) | 期刊 / Journal | Batch 02 | E=1−zθ and R=θ/(w−θ), ratio 0<θ<1 and z,w≥1. Equality gives reciprocal metallic/golden mean with p=zw; unique ratio and witness. Physical positivity follows for equal efficiency. No coverage of later distinct reversible setup. | [Source](https://arxiv.org/pdf/2006.04745) |
| [PB2025Q25](../PhysicsPilot/Batch02/PB2025Q25.lean) | 竞赛 / Contest | Batch 02 | Equipartition f degrees, fixed amount n mol, nonzero ΔT; U=f nRT/2, H=U+PV, ideal gas PV=nRT. Cv=f nR/2, Cp=(f+2)nR/2 and ratio (f+2)/f; diatomic classical regime f=5 gives7/5=1.4 (D), vibrations neglected; not all-temperature gas. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=6) |
| [PB2025Q33](../PhysicsPilot/Batch02/PB2025Q33.lean) | 竞赛 / Contest | Batch 02 | Insulated equal-volume piston/vacuum system, negligible piston mass, no external heat or work. First law, monatomic internal energy, ideal gas EOS yield Tf=T1 (A) and Pf=P1/2; witness. Free expansion, not reversible adiabatic compression. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=8) |
| [PB2025Q40](../PhysicsPilot/Batch02/PB2025Q40.lean) | 竞赛 / Contest | Batch 02 | Carnot cycle; Q1 and Q3 positive heat magnitudes, Q2=Q4=0, zero net internal energy change, efficiency W/Q1. Derive W=Q1−Q3, η=1−Q3/Q1 (D), <1; additional entropy balance yields 1−Tc/Th and strict bounds. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=10) |
| [RyuGeneralizedEfficiencyOptimum](../PhysicsPilot/Batch02/RyuGeneralizedEfficiencyOptimum.lean) | 期刊 / Journal | Batch 02 | Multiply fixed-DoF efficiency rational expression by (1+γ)², H=T'h, C=T'c, Δ remains actual temperature difference not forced H−C. Correct optimizer √(1+Z(H+C)/2) and source maximum; explicitly fixed positive modified temperatures and DoFs. Not claim… | [Source](https://arxiv.org/pdf/1810.11148) |
| [YuanFiniteReservoirEntropy](../PhysicsPilot/Batch02/YuanFiniteReservoirEntropy.lean) | 期刊 / Journal | Batch 02 | Constant positive heat capacities and positive temperatures: log entropy balance, weighted geometric reversible equilibrium, exponential irreversible shift, lost work exact and nonnegative for σ≥0. Does not claim derivation of minimal entropy product… | [Source](https://arxiv.org/pdf/2107.11342) |
| [JohalLowDissipationContactOptimum](../PhysicsPilot/Batch03/JohalLowDissipationContactOptimum.lean) | 期刊 / Journal | Batch 03 | Explicit positive low-dissipation work/contact-time model; global maximum power and attaining contact times. | [Source](https://doi.org/10.1103/PhysRevE.96.012151) |
| [KimTriangularFinResistance](../PhysicsPilot/Batch03/KimTriangularFinResistance.lean) | 期刊 / Journal | Batch 03 | Exact total effective area as bare cylindrical surface minus occluded base area plus efficient fin surfaces, with source triangular fin area; when h and η stay fixed and both effective areas are positive, increasing fin count lowers thermal resistanc… | [Source](https://www.mdpi.com/1996-1073/10/8/1183) |
| [RufeilFioriDrivenTwoStateRelaxation](../PhysicsPilot/Batch03/RufeilFioriDrivenTwoStateRelaxation.lean) | 期刊 / Journal | Batch 03 | E. Rufeil Fiori & C. Maes, “Heat capacity of periodically driven two-level systems,” Physical Review E 110 024121 (2024), DOI 10.1103/PhysRevE.110.024121, arXiv:2404.19426 §III.B equations III.9–10, p.7. Rates α=e^(−x)/(2cosh x), δ=e^x/(2cosh x), x=β… | [Source](https://doi.org/10.1103/PhysRevE.110.024121) |
| [WangPCMResistanceEffectiveness](../PhysicsPilot/Batch03/WangPCMResistanceEffectiveness.lean) | 期刊 / Journal | Batch 03 | Heating-system tubular storage model, fixed physical properties (solid/liquid separately), ignores natural convection and inlet effects as stated. Reconstruct radius from liquid fraction; at fixed material and flow coefficients, radius and resistance… | [Source](https://www.mdpi.com/2071-1050/13/24/13683) |

<a id="electromagnetism"></a>

## 电磁学与电路 / Electromagnetism & circuits

| Module | Type | Batch | Model scope / 定理范围 | Source |
|---|---|---|---|---|
| [AnjosFibonacciNetworkDuality](../PhysicsPilot/Batch02/AnjosFibonacciNetworkDuality.lean) | 期刊 / Journal | Batch 02 | Finite recursive series/parallel duality; reciprocal resistance growth diverges under positive assumptions; arXiv v1 local typo separately noted. | [Source](https://arxiv.org/pdf/2409.00229v1) |
| [PB2025Q22](../PhysicsPilot/Batch02/PB2025Q22.lean) | 竞赛 / Contest | Batch 02 | Visually verified topology: 8 Ω series, 12 Ω and 6 Ω parallel branches, 2 A along 12 Ω branch. Common branch voltage, Ohm law, KCL/KVL derive general network equation, other branch4 A, total6 A, branch24 V, supply72 V, witness. D. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=6) |
| [PB2025Q46](../PhysicsPilot/Batch02/PB2025Q46.lean) | 竞赛 / Contest | Batch 02 | Two positive resistors across same nonzero DC source voltage, branch voltage=IR and P=VI. PR=V², k-fold-power iff inverse resistance ratio, P_B=4P_A iff R_B=R_A/4 (A). | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=11) |
| [AlJaberStepwiseCapacitor](../PhysicsPilot/Batch03/AlJaberStepwiseCapacitor.lean) | 期刊 / Journal | Batch 03 | S.M. Al-Jaber & I. Saadeddin, “Theoretical and Experimental Analysis of Energy in Charging a Capacitor by Step-Wise Potential,” JAMP 8 (2020), DOI 10.4236/jamp.2020.81004, publisher full text §2 eqs.6–13. Initially uncharged ideal capacitor, N positi… | [Source](https://doi.org/10.4236/jamp.2020.81004) |
| [PB2026Q32](../PhysicsPilot/Batch03/PB2026Q32.lean) | 竞赛 / Contest | Batch 03 | Constant-voltage ideal parallel lamps, independent positive resistance branches, current summation; added one or any nonempty disjoint set strictly increases source current, A. | [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=7) |
| [PB2026Q46](../PhysicsPilot/Batch03/PB2026Q46.lean) | 竞赛 / Contest | Batch 03 | Ordered positive resistances and ideal series/parallel equations, general discriminant and uniquely R1=24,R2=48 Ω, C. | [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=10) |
| [SciamandaCapacitorSharing](../PhysicsPilot/Batch03/SciamandaCapacitorSharing.lean) | 期刊 / Journal | Batch 03 | Robert J. Sciamanda, “Mandated energy dissipation—e pluribus unum,” AJP 64 (1996), 1291–1293, DOI 10.1119/1.18373, author copy, Fig.1. Fig.1 starts with one charged capacitor and one uncharged; charge conservation, common equilibrium voltage, loss fr… | [Source](https://doi.org/10.1119/1.18373) |
| [PB2025Q42Erratum](../PhysicsPilot/PB2025Q42Erratum.lean) | 独立勘误 / Correction | Batch 01 | Cross product yields +z; final multiple-choice answer −y unchanged. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=10) |
| [PB2025Q49Erratum](../PhysicsPilot/Batch02/PB2025Q49Erratum.lean) | 独立勘误 / Correction | Batch 02 | Electric field points along negative x and potential zero; source explanation sign/cancellation corrected; answer E unchanged. | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=12) |

<a id="optics-imaging"></a>

## 光学与成像 / Optics & imaging

| Module | Type | Batch | Model scope / 定理范围 | Source |
|---|---|---|---|---|
| [PB2025Q43](../PhysicsPilot/Batch02/PB2025Q43.lean) | 竞赛 / Contest | Batch 02 | Thin converging lens paraxial regime, 0<s<f, signed real/virtual image distance. f(s+si)=s·si, mag·s=−si. Derives si=−fs/(f−s)<0, mag=f/(f−s)>1, constructive witness (C virtual upright larger). | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=11) |
| [ThurowDepthOfField](../PhysicsPilot/Batch02/ThurowDepthOfField.lean) | 期刊 / Journal | Batch 02 | The DOI authors and article confirmed. F-number f/D, source hyperfocal parameter f²/(Nc) (not alternative convention adding f), near/far expressions agree exactly. Derived from ideal paraxial blur diameter with f<g,u and finite far point g−f<h; no em… | [Source](https://downloads.hindawi.com/journals/jamc/2009/198732.pdf) |
| [FaderoLITETiltMonotonic](../PhysicsPilot/Batch03/FaderoLITETiltMonotonic.lean) | 期刊 / Journal | Batch 03 | Exact arcsin formula for biological microscope tilt with positive excitation wavelength and sheet width, physical domain coefficient ≤ width. Product width×sin(tilt) fixed, tilt strictly decreases on this domain. Source describes trend in its figure;… | [Source](https://rupress.org/jcb/article/217/5/1869/38897/LITE-microscopy-Tilted-light-sheet-excitation-of) |
| [GaussianSparrowResolution](../PhysicsPilot/Batch03/GaussianSparrowResolution.lean) | 期刊 / Journal | Batch 03 | E.J. Rees et al., “Blind assessment of localisation microscope image resolution,” Optical Nanoscopy 1:12 (2012), DOI 10.1186/2192-2853-1-12, institutional original article PDF p.4. Article's Gaussian PSF / LEF Sparrow limit separation >2σ. Lean uses … | [Source](https://doi.org/10.1186/2192-2853-1-12) |
| [MaCameraSNRCrossover](../PhysicsPilot/Batch03/MaCameraSNRCrossover.lean) | 期刊 / Journal | Batch 03 | Their photon/read-noise formula with excess parameter 1 for EMCCD and 0 otherwise; as in source, dark-current noise neglected. For equal positive incident photon signal s and positive efficiencies qc,qe, the strict model crossover iff qe² rc²−qc² re²… | [Source](https://www.nature.com/articles/s41598-017-01606-6) |
| [MadridWolffLightSheetScaling](../PhysicsPilot/Batch03/MadridWolffLightSheetScaling.lean) | 期刊 / Journal | Batch 03 | Exact sheet height, effective NA, half-waist and Rayleigh-length model. In the unclipped-beam regime, algebraic height×half-waist invariant and scaling by factor k of long focal-length magnitude: height ×k, half-waist /k, Rayleigh length /k². Formal … | [Source](https://www.mdpi.com/2409-9279/2/3/56) |
| [PB2026Q41](../PhysicsPilot/Batch03/PB2026Q41.lean) | 竞赛 / Contest | Batch 03 | Fixed object-screen distance, distinct paraxial thin-lens focus positions, conjugate x+y=L and f=xy/(x+y), for x20,y30 cm yields L50,f12 cm, D. | [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=9) |

<a id="measurement"></a>

## 测量、误差与数学模型 / Measurement & model uncertainty

| Module | Type | Batch | Model scope / 定理范围 | Source |
|---|---|---|---|---|
| [PB2025Q07](../PhysicsPilot/Batch02/PB2025Q07.lean) | 竞赛 / Contest | Batch 02 | Speed d/t; d=5 m, t=1 s; independent centered errors sd=0.1 m, st=0.02 s, first-order error propagation. Exact finite perturbation identity and remainder, weighted second-moment expansion with zero cross moment, relative variance, uncertainty sqrt(1/… | [Source](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=3) |

[Machine-readable topics](TOPICS.csv) · [Curated assignments](assignments.csv). After catalogue additions update assignments, run `python3 generate_topics.py .`, then `--check`.
