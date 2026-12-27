# Independent physics Batch03 source and prior-art review (2026-12-27)

Reviewed the official AAPT source PDFs and official solution PDFs for both years, the source-specific Johal paper, all 10 contest Lean files and both erratum companions, and the five supplementary journal models. This is a bounded exact/direct-cover prior-art check, not a claim of new physics laws or exhaustive global novelty. All model conclusions are mathematical deductions conditional on explicit textbook or paper assumptions. No empirical verification is claimed.

## Contest source fidelity

| Module | Independent check |
|---|---|
| PB2025Q08 | [Official Q8 p3](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=3), correct C. Assumes fixed relative-water speed, steady positive current smaller than swimmer speed, positive crossing width. Ground-speed squared bounds and unequal upstream/downstream endpoints answer C; crossing-time bound and new endpoints theorem close the attainment issue. |
| PB2025Q12 | [Official Q12 p4](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-25.pdf#page=4), correct D. Equal mass, stationary free bob and elastic collision; conservation allows both unchanged and exchange branches. An actual nonzero transfer excludes unchanged branch, zero speed/height follows. Source angle proof now included with pendulum geometry and angle-domain assumptions. This is a conditional ideal head-on collision, not generic collision dynamics. |
| PB2026Q08 | [Q8 p3](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=3), D; 70kg and ±1.5 m/s², source solution uses g=10, readings805/595=23/17. |
| PB2026Q12 | [Q12 p4](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=4), C; F applied to smaller block m connected to 3m by light rope, frictionless plane. Correct tension, general positive-mass Newton-law solution. |
| PB2026Q30 | [Q30 p7](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=7), B; I=5, ω=2, J=2 gives ω'=5. General kinetic-energy increase uses conserved angular momentum and smaller positive inertia; not asserting energy conservation. |
| PB2026Q32 | [Q32 p7](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=7), A; official solution assumes voltage remains fixed. Positive independent parallel branch currents add; statement models ideal source regulation explicitly. |
| PB2026Q41 | [Q41 p9](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=9), D; 20 and30cm are positions from object with fixed screen, hence L=50, f=12. Uses conjugate focus relation in ideal thin-lens model; stronger formal algebra permits additional nonphysical solutions only as assumptions, no external optics assertion. |
| PB2026Q42 | [Q42 p9](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=9), A; ideal no-slip motor/cylinder massless string lifts block, T−Mg=Ma, τ−TR=Iα; relation and resulting α equation are faithful. |
| PB2026Q44 | [Q44 p10](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=10), C&D; equal Earth period, Moon g=1.6; the comparison assumes ideal spring gravity-independent period and small-angle pendulum; ratio5/2 uses customary gEarth=10 as in exam. Existing Physlib pendulum formula is a related building block, not an independent new pendulum law; full source-specific spring-versus-lunar-pendulum comparison not located. |
| PB2026Q46 | [Q46 p10](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=10), C; series72Ω parallel16Ω and R1<R2 imply R1=24,R2=48. Correct general discriminant too. |

## Errata (not primary count)

- PB2026Q31Erratum: [question p7](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=7) and [official solution p2](https://aapt.org/Programs/PhysicsBowl/upload/2026-Answers-solutions.pdf#page=2) explicitly show answer B and explanation that the buoyant force doubles. For new floating equilibrium, both forces instead equal same mg; doubled density yields half displaced volume. Correct answer unchanged, explanation mistake unambiguously scoped to equilibrium. Holding volume fixed would be a different case.
- PB2026Q49Erratum: [question p10](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2026.pdf#page=10), [official solution p3](https://aapt.org/Programs/PhysicsBowl/upload/2026-Answers-solutions.pdf#page=3). The answer sheet explicitly acknowledges the sign/order swap in C. Correct expression positive for nonzero positive flow through a narrowing tube by horizontal incompressible continuity and Bernoulli assumptions. This is independent verification of an already acknowledged error, not first discovery. Physlib contains a prior general Bernoulli law; that is compatible with, not a reason to count this correction as a new theorem.

## Journal model checks

| Module | Primary source and scope |
|---|---|
| JohalLowDissipationContactOptimum | [Author preprint arXiv:1704.00892v2, pp1–2](https://arxiv.org/pdf/1704.00892v2#page=2), DOI 10.1103/PhysRevE.96.012151, Eqs3–5/8–9/12/17. Source model work is D−σh/t−σc/u and power divides total contact time t+u; contact-time optimum and Pmax are correct. Global upper-bound argument is mathematically independent of derivative stationarity, uses positive departure parameters. Adiabatic time ignored; fixed ideal model, not empirical performance or universal thermodynamic limit. |
| MaCameraSNRCrossover | [Sci Rep original, PDF p8](https://www.nature.com/articles/s41598-017-01606-6.pdf#page=8), 10.1038/s41598-017-01606-6. Exact SNR formula, excess-noise 1 EMCCD/0 others and neglect dark current confirmed. Algebraic comparison uses positive common signal and efficiencies; no empirical camera threshold claim. |
| FaderoLITETiltMonotonic | [J Cell Biol article Eq8](https://rupress.org/jcb/article/217/5/1869/38897/LITE-microscopy-Tilted-light-sheet-excitation-of), 10.1083/jcb.201710087. Exact arcsin of sqrt(2 ln2)×λ/(πw) with physical input range, product identity and strict decreasing function. The paper's qualitative description of exponential decrease is not asserted as an exact law. Mathematical model only, no optical hardware plan or biological performance inference. |
| MadridWolffLightSheetScaling | [PMC primary article §2, Eqs2/4/5/6](https://pmc.ncbi.nlm.nih.gov/articles/PMC6789549/), 10.3390/mps2030056. All focal-length factors and factors 2/4 match; waist variable is half-width w0, not full waist. Invariant and scale covariance under unclipped model are algebraic consequences. Scope excludes clipping and actual operating limits. |
| WangPCMResistanceEffectiveness | [Primary article §3.3 Eqs9/13/14/15](https://www.mdpi.com/2071-1050/13/24/13683), 10.3390/su132413683. Radius formula, cylindrical log thermal resistance and exponential effectiveness match Eq13–15; positive thermal resistance and fixed coefficients ensure claimed monotonicity. Does not claim changing liquid fraction alone predicts total COP or experimental performance. Source Eq11 HTML ambiguous; avoid claiming a confirmed printing error without independent rendered PDF evidence. |
| KimTriangularFinResistance | [Primary article §3 Eqs2–4](https://www.mdpi.com/1996-1073/10/8/1183), 10.3390/en10081183. Source area model and triangular-fin area exactly match. Conditional resistance decrease iff gain from effective fin surface exceeds covered base area at fixed h/η. Source's own h varies with spacing via convection, so theorem does not assert empirical fin-count optimum. |

The previous Batch02 ThurowDepthOfField concerns blur circle and near/far object limits under thin-lens focus, rather than sensor signal/excess noise (Ma), illumination-sheet angular relation (Fadero), or light-sheet height/effective numerical aperture/half-waist (Madrid-Wolff). No precise/direct cover in that prior model. PB2026Q41 uses conjugate focus positions for fixed screen, not defocus tolerance. Related common optics laws are not counted as novel.

## Public prior-art screen

Independently reviewed root's raw canonical output (Workbook+Plus 140214, LeanPhysBench200, FormalScience200, Physlib1979, Lean4PHYS30, QuantumLean10, pinned miniF2F/ProofNet/CompFiles, Mathlib6305, math archive982, physics archive27). Also ran broadened corpus queries for swimmer/stream, elastic collision, equal-sum/squared-sum algebra, buoyant force, Bernoulli, focal lens and low-dissipation optimal power. Workbook's lone Q12-algebra broad hit index78839 concerns Vieta symmetric sums, not equal-mass collision. LeanPhysBench index195 Ch7_Q1 concerns a completely inelastic collision of two masses sticking to a spring, not source's elastic exchange. No direct Q8/Q12/Q31/Q41/Johal target found in these broader scans. Exact web queries with AAPT PhysicsBowl year/number/phrases, source DOI/author/formula and Lean/GitHub/Pith/ATLAS returned ordinary educational/peer-reviewed sources, no matching publicly indexed Lean theorem. Q49's Bernoulli general antecedent is existing, and correction is not counted. Public search is necessarily bounded; no global-first claim.

## Strict log identity checks

All 18 reviewed modules (10 contest, 2 errata, Johal and 5 other papers) had a final EXIT=0 log, exact current SHA256 present in their corresponding log and no error/warning/sorryAx. The two strengthened 2025 modules were rechecked after root's changes: Q08 now includes endpoints, Q12 sourceAngle, each audited with standard axioms. Root will independently rerun strict compiler for locked selection. Source claims and formal scopes reviewed; no exact prior-art blocker identified.


# Batch03 number-group journal review (independent)

Source statements, models and prior overlap were checked against actual Lean declarations, the publicly readable primary source/article records, the earlier physics catalog and the current contest module. All accepted proofs concern mathematical idealizations, not empirical equipment or imaging performance.

| Candidate | Source fidelity, scope and disposition |
|---|---|
| SciamandaCapacitorSharing | **Accept.** Sciamanda AJP 64 (1996), author [Fig.1](https://sciamanda.com/Mandated.pdf#page=2) describes one charged, one uncharged capacitor, isolated charge conservation and equilibrium-energy loss dependent only on capacitances. Local equations correctly model common voltage and quadratic electrostatic energies; arbitrary initial signed voltages give a stronger formula, and the special fraction follows for nonzero initial voltage. No transient dissipation mechanism is claimed. |
| AlJaberStepwiseCapacitor | **Accept.** Al-Jaber–Saadeddin [publisher §2](https://www.scirp.org/html/4-1721740_97558.htm), Eqs.6–13, assumes steps settled for times long compared with RC. Exact cumulative loss, stored and supplied energy formulas follow from equal increments and assumed per-step classical quadratic loss. Strict decrease needs C>0 and V≠0. Algebraic extension outside j≤N or to signed V is harmless; physical domain stated. Unlike Sciamanda, this is cumulative driven charging of one capacitor, not two-capacitor isolated charge sharing. |
| GaussianSparrowResolution | **Accept.** Rees et al. [institutional paper p.4](https://api.repository.cam.ac.uk/server/api/core/bitstreams/29784f81-f543-4eee-b73e-54449daaf436/content#page=4) explicitly states the Gaussian Sparrow separation threshold >2σ. Lean uses actual real exponential functions centered at ±d and two actual derivatives, proves stationarity, exact midpoint curvature and positive/zero equivalences. The local mathematical criterion is faithfully scoped, not a global proof about real specimen images. |
| SasianBesselPrincipalPlanes | **Exclude from count despite valid source model and strict pass.** The [author-affiliation record](https://experts.arizona.edu/en/publications/simple-and-accurate-method-for-determining-lens-focal-length/) states this exact thick-lens Bessel formula. However the assumed principal-plane relation is exactly the conjugate quadratic of batch03 contest PB2026Q41 after replacing L by S=L−PP; the displacement identity is a direct algebraic consequence of the same sum/product relations. The additional 4f≤S threshold and coincident-root boundary are valid distinct strengthening, but core overlap is too strong for conservative counting. Replace rather than claim a second independent mathematical model. |

Earlier Batch02 ThurowDepthOfField (blur/hyperfocal bounds) and PB2025Q43 (signed virtual-image magnification) use basic lens laws but do not subsume the three accepted non-lens models. No earlier capacitor-sharing, equal-step charging or Gaussian resolution target was located in the 27 prior physics pilot modules. Targeted indexed queries of capacitor charge sharing, stepwise charging and Gaussian Sparrow/equal-variance bimodality combined with Lean, GitHub, Physlib, Pith and Trough yielded ordinary source/teaching references but no precise prior Lean declaration. The staging worker's named corpus checks remain bounded evidence rather than proof of global firstness.

Original lock hash manifest passed for all four initial candidates. Original logs contained 14 dependency audit records, only propext/Classical.choice/Quot.sound and exit 0. Fresh independent strict recompilation of the three accepted files also completed with exit 0, log paths under root_audit/number_independent. These three produced 11 standard audit records. No source edits made.

15fb60c9bddcbc5d02c7217f278bbb8cdf201b8a391bd21a569d4d527a39f1b8  journal_group_number/AlJaberStepwiseCapacitor.lean
'PhysicsBatch03.AlJaberStepwiseCapacitor.loss_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysicsBatch03.AlJaberStepwiseCapacitor.input_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysicsBatch03.AlJaberStepwiseCapacitor.final_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysicsBatch03.AlJaberStepwiseCapacitor.more_steps_less_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0

8bedaab5ccdf6c64277700fb20360c755b569edf0d3381098d907e0dd5ac560b  journal_group_number/GaussianSparrowResolution.lean
'PhysicsBatch03.GaussianSparrowResolution.stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysicsBatch03.GaussianSparrowResolution.midpoint_curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysicsBatch03.GaussianSparrowResolution.sparrow' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0

7d31ebfd2473f65e4601cd8def0c2efb0a53753b41f91a1f8a961cf7bd3bc76c  journal_group_number/SciamandaCapacitorSharing.lean
'PhysicsBatch03.SciamandaCapacitorSharing.common_voltage' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysicsBatch03.SciamandaCapacitorSharing.loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysicsBatch03.SciamandaCapacitorSharing.dissipative' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysicsBatch03.SciamandaCapacitorSharing.initially_uncharged_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0

## Replacement: RufeilFioriDrivenTwoStateRelaxation

The primary arXiv [article §III.B, p.7](https://arxiv.org/pdf/2404.19426#page=7) explicitly specifies rates in Eq.(III.9) with x=β(t)D(t)/2, and Eq.(III.10) simplifies the excited-state equation to p'=α−p. The Lean model uses exactly the two positive normalized rates and the two directional terms of the master equation. A difference of two solutions with the same drive therefore has derivative equal to its negative; the integrating-factor proof gives the exact exponential difference and absolute difference. This is a legitimate mathematical consequence of the stated rate model; no claim of existence for arbitrary discontinuous drive, actual heat capacity, experimental accuracy or calibration. The theorem is stated conditional on actual differentiable solutions, with t≥0 implicit only when interpreting decay (the identity all real t is stronger).

No prior exact model in the earlier physics 27 modules. Physlib's canonical two-state equilibrium thermodynamics is distinct from this driven master equation. Indexed public searches for author/source ID arXiv:2404.19426 plus Lean/GitHub/Pith and two-state master equation/exponential relaxation found no precise matching Lean; direct Pith URL inaccessible, not counted as confirmed content. Generic ODE integration principles are mathematical infrastructure, not proof of this source-specific rate normalization. Source fidelity is sound; lock status to be updated after the staging worker's strict pass.

Final replacement independent strict compilation passed; 4 further standard dependency audit records. Total accepted four: 15 standard declarations, zero warnings/errors. Source hash and actual log:
3ee6ec29a556227229b490e9b1414ed20b3d72d70518f7f7b3712dcbd5cac072  journal_group_number/RufeilFioriDrivenTwoStateRelaxation.lean
'PhysicsBatch03.RufeilFioriDrivenTwoStateRelaxation.rate_normalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysicsBatch03.RufeilFioriDrivenTwoStateRelaxation.simplified_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysicsBatch03.RufeilFioriDrivenTwoStateRelaxation.relaxation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysicsBatch03.RufeilFioriDrivenTwoStateRelaxation.absolute_relaxation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
