# Bounded public prior-art screening

See [contest](CONTEST_SOURCES.md) and [journal sources](JOURNAL_SOURCES.md). Exact or directly covering public statements were to be excluded, including incomplete formal statements. Generic mathematical machinery is not an exact statement of a source-specific model. No worldwide priority is asserted.

## Root canonical count results

```text
lean_workbook.json 140214 {'PB2026Q08': [], 'PB2026Q12': [], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': [], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}
LeanPhysBench_v0.json 200 {'PB2026Q08': [], 'PB2026Q12': [], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': [], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}
FormalPhysics.json 200 {'PB2026Q08': [], 'PB2026Q12': [], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': [], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}
physlib 1979 {'PB2026Q08': [], 'PB2026Q12': [], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': ['PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/Hohmann/Optimality/Bielliptic.lean'], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}
Lean4PHYS 30 {'PB2026Q08': [], 'PB2026Q12': [], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': [], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}
QuantumLean-Bench 10 {'PB2026Q08': [], 'PB2026Q12': [], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': [], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}
miniF2F-lean4 492 {'PB2026Q08': [], 'PB2026Q12': [], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': [], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}
ProofNet 131 {'PB2026Q08': [], 'PB2026Q12': [], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': [], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}
compfiles 683 {'PB2026Q08': [], 'PB2026Q12': [], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': [], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}
Mathlib 6305 {'PB2026Q08': [], 'PB2026Q12': ['Probability/Kernel/IonescuTulcea/Traj.lean'], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': [], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}
LeanMathProofs 982 {'PB2026Q08': [], 'PB2026Q12': [], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': [], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}
PhysicsPilot 27 {'PB2026Q08': [], 'PB2026Q12': [], 'PB2026Q41': [], 'PB2026Q42': [], 'PB2026Q46': [], 'PB2026Q44': [], 'PB2026Q32': [], 'PB2025Q08': [], 'PB2025Q12': [], 'PB2026Q30': [], 'JohalLowDissipationContactOptimum': []}

```

## Additional journal exact/synonym check

```text
physics-research/prior/physlib/PhyslibAlpha.lean:856:public import PhyslibAlpha.QuantumMechanics.Blackbody.RayleighJeans
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:13:# Planck's law lies strictly below the Rayleigh–Jeans law
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:19:(equipartition) and the spectral radiance is the Rayleigh–Jeans law `2 ν² kB T / c²`.
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:34:- `rayleighJeans` : the Rayleigh–Jeans spectral radiance `2 ν² kB T / c²`.
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:35:- `spectralRadiance_lt_rayleighJeans` : Planck's law is strictly below Rayleigh–Jeans.
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:41:- C. Planck's law and the Rayleigh–Jeans law
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:46:* https://en.wikipedia.org/wiki/Rayleigh%E2%80%93Jeans_law
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:174:## C. Planck's law and the Rayleigh–Jeans law
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:192:/-- The Rayleigh–Jeans spectral radiance `2 ν² kB T / c²` of a black body `B`. -/
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:193:noncomputable def rayleighJeans (B : BlackBody) (c : SpeedOfLight) (kB : BoltzmannConstant)
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:197:/-- The Rayleigh–Jeans law is `2 ν² / c²` times the mean energy of the classical oscillator. -/
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:198:lemma rayleighJeans_eq_meanEnergy (B : BlackBody) (c : SpeedOfLight) (kB : BoltzmannConstant)
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:200:    B.rayleighJeans c kB ν
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:202:  rw [classicalOscillator_meanEnergy kB hT, rayleighJeans]
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:205:/-- Planck's law lies strictly below the Rayleigh–Jeans law at every positive frequency and
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:207:lemma spectralRadiance_lt_rayleighJeans (B : BlackBody) (c : SpeedOfLight)
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:209:    B.spectralRadiance c kB ν < B.rayleighJeans c kB ν := by
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean:211:  rw [spectralRadiance_eq_meanEnergy B c kB hν hT, rayleighJeans_eq_meanEnergy B c kB ν hT]
physics-research/prior/physlib/PhyslibAlpha/QuantumMechanics/Blackbody/StefanBoltzmann.lean:28:in terms of the constants of nature. The classical Rayleigh–Jeans law `BlackBody.rayleighJeans`
physics-research/prior/physlib/PhyslibAlpha/Mathematics/TauCeti/Analysis/InnerProductSpace/CourantFischer.lean:16:decreasingly sorted eigenvalues of a symmetric endomorphism through its Rayleigh form.
physics-research/prior/physlib/PhyslibAlpha/Mathematics/TauCeti/Analysis/InnerProductSpace/CourantFischer.lean:22:through its Rayleigh form.  The same argument gives monotonicity under quadratic-
physics-research/prior/physlib/PhyslibAlpha/Mathematics/TauCeti/Analysis/InnerProductSpace/CourantFischer.lean:28:  diagonal expansion of the Rayleigh form in an eigenbasis.
physics-research/prior/physlib/PhyslibAlpha/Mathematics/TauCeti/Analysis/InnerProductSpace/CourantFischer.lean:55:  - A.7. Cauchy interlacing and Rayleigh–Ritz bounds
physics-research/prior/physlib/PhyslibAlpha/Mathematics/TauCeti/Analysis/InnerProductSpace/CourantFischer.lean:65:* J. K. L. MacDonald, *Successive Approximations by the Rayleigh-Ritz Variation Method*,
physics-research/prior/physlib/PhyslibAlpha/Mathematics/TauCeti/Analysis/InnerProductSpace/CourantFischer.lean:254:of the infimum of the Rayleigh quotient `re ⟪T x, x⟫` over the unit vectors of
physics-research/prior/physlib/PhyslibAlpha/Mathematics/TauCeti/Analysis/InnerProductSpace/CourantFischer.lean:265:  -- Uniform Rayleigh lower bound: every unit vector has quadratic form at least
physics-research/prior/physlib/PhyslibAlpha/Mathematics/TauCeti/Analysis/InnerProductSpace/CourantFischer.lean:544:/-! ### A.7. Cauchy interlacing and Rayleigh–Ritz bounds -/
physics-research/prior/physlib/QuantumInfo/ForMathlib/Majorization.lean:651:The **Rayleigh quotient bound**:

lean_workbook.json 140214 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}
LeanPhysBench_v0.json 200 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}
FormalPhysics.json 200 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}
physlib 1979 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}
Lean4PHYS 30 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}
QuantumLean-Bench 10 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}
miniF2F-lean4 492 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}
ProofNet 131 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}
compfiles 683 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}
Mathlib 6305 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}
LeanMathProofs 1042 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}
PhysicsPilot 27 {'SciamandaCapacitorSharing': [], 'AlJaberStepwiseCapacitor': [], 'RufeilFioriDrivenTwoStateRelaxation': [], 'GaussianSparrowResolution': []}

```
