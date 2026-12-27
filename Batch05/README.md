# Batch 05 / 第五批物理形式化

20 source-specific deductions (10 contest, 10 journal); exact conditional models, not empirical proofs. Two independently checked source-local corrections are separate.

## Competition problems / 竞赛题

- [PB2023Q17](../PhysicsPilot/Batch05/PB2023Q17.lean) — Similar-triangle velocity relation v=Hu/(H-h); source v=10 m/s. [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=5)
- [PB2023Q18](../PhysicsPilot/Batch05/PB2023Q18.lean) — Unique ideal air time1s, entry speed10, water time4s, depth40m. [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=5)
- [PB2023Q20](../PhysicsPilot/Batch05/PB2023Q20.lean) — Exact trig components from diagram; 9.54<a<9.64, nearest9.59m/s². [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=5)
- [PB2023Q23](../PhysicsPilot/Batch05/PB2023Q23.lean) — Exact T=20001/20000s; lag=86400/20001s in (4.315,4.325). [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=5)
- [PB2023Q26](../PhysicsPilot/Batch05/PB2023Q26.lean) — Attained maximum 2πfA, source 137.5<vmax<138.5 m/s. [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=6)
- [PB2023Q27](../PhysicsPilot/Batch05/PB2023Q27.lean) — T=10m(3c-1), all c in [1/2,1] satisfy T≤20 iff m≤1, witness. [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=6)
- [PB2023Q29](../PhysicsPilot/Batch05/PB2023Q29.lean) — Mean mass-equivalent reading M=147v/1000 between .825 and .835kg. [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=6)
- [PB2023Q31](../PhysicsPilot/Batch05/PB2023Q31.lean) — v²=(k−1)gr, source v²=150 and 12.2<v<12.3, nearest12.3. [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=6)
- [PB2023Q39](../PhysicsPilot/Batch05/PB2023Q39.lean) — General partial pressure relation P=p₁V₁/V₂+p₂; source .8atm. [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=8)
- [PB2023Q49](../PhysicsPilot/Batch05/PB2023Q49.lean) — Increasing net reactance, phase angle and inductive reactance; decreasing current implies larger impedance, positive final reactance and lower resistive power. [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=10)

## Journal models / 期刊模型

- [FBGTemperatureCompensation](../PhysicsPilot/Batch05/FBGTemperatureCompensation.lean) — Eqs. (7)–(9): exact compensated strain, mismatch error and identifiability of strain/temperature under nondegenerate calibration.. [Source](https://www.mdpi.com/1424-8220/23/14/6499)
- [GABMoistureIsotherm](../PhysicsPilot/Batch05/GABMoistureIsotherm.lean) — Eq. (16): GAB equilibrium moisture strict monotonicity on positive denominator branch; zero activity and denominator positivity.. [Source](https://www.mdpi.com/2304-8158/13/2/197)
- [HamiltonCrosserConductivity](../PhysicsPilot/Batch05/HamiltonCrosserConductivity.lean) — Eq. (3): positive denominator, increasing particulate fraction at higher particle conductivity, algebraic endpoint identities.. [Source](https://www.mdpi.com/1996-1944/12/24/4217)
- [IsotropicSkyGroundTilt](../PhysicsPilot/Batch05/IsotropicSkyGroundTilt.lean) — Eqs. (1),(4)–(7): exact complementary view factors, nondirect irradiance bounds and angle-independence criterion.. [Source](https://www.mdpi.com/1996-1073/17/14/3444)
- [MFIUFCakeFiltration](../PhysicsPilot/Batch05/MFIUFCakeFiltration.lean) — Eqs. (1)–(6): recover cake-phase fouling index from pressure slope; normalized formula and concentration identifiability at fixed properties.. [Source](https://www.mdpi.com/2077-0375/13/5/535)
- [NTCBetaCalibration](../PhysicsPilot/Batch05/NTCBetaCalibration.lean) — Eqs. (3),(6): temperature increase reduces resistance; exact log-ratio and beta recovery from two samples.. [Source](https://www.mdpi.com/2079-9292/12/10/2188)
- [PassiveAcousticAbsorption](../PhysicsPilot/Batch05/PassiveAcousticAbsorption.lean) — Eq. (8): absorption between zero and one, exact energy shortfall, unity iff matched real impedance and zero reactance.. [Source](https://www.mdpi.com/1996-1944/12/13/2099)
- [PhotodetectorShotNoise](../PhysicsPilot/Batch05/PhotodetectorShotNoise.lean) — §2.3 p.3: exact detectivity square, area independence at fixed dark current density and strict decrease with density.. [Source](https://pmc.ncbi.nlm.nih.gov/articles/PMC10707280/)
- [QCMDensityViscosity](../PhysicsPilot/Batch05/QCMDensityViscosity.lean) — Eq. (2): equal measured frequency shift iff equal viscosity-density product; physically positive distinct indistinguishable pairs.. [Source](https://pmc.ncbi.nlm.nih.gov/articles/PMC9672453/)
- [SternVolmerWineOxygen](../PhysicsPilot/Batch05/SternVolmerWineOxygen.lean) — Eq. (12): exact concentration inverse, decreasing lifetime, and two-point Stern–Volmer coefficient recovery.. [Source](https://www.mdpi.com/1424-8220/18/4/1130)

## Independent corrections / 独立勘误

- [PB2023Q33Erratum](../PhysicsPilot/Batch05/PB2023Q33Erratum.lean) — Literal104kW yields 0.02184%; intended10^4 kW yields2.1% in source ideal model. [Source](https://aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-J-2023-2.pdf#page=7)
- [GABPolynomialErratum](../PhysicsPilot/Batch05/GABPolynomialErratum.lean) — Eq. (17) and following recovery formulas mismatch Eq. (16); corrected polynomial and parameter identities proved with exact counterexamples. Source p.9 visually checked. Not counted as main.. [Source](https://mdpi-res.com/d_attachment/foods/foods-13-00197/article_deploy/foods-13-00197.pdf?version=1704695781#page=9)

[Source scopes and bounded public screening](PRIOR_ART.md) · [Verification](VERIFICATION.txt) · [Independent review](LIGHT_REVIEW.md)
