# The three-dimensional Ising model in Lean

**We put both repositories together in a rush, so their architecture is currently a complete mess and will be refactored later.**

---

This repository proves the [29 statements](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/eab1aaf83352b7f31cd5796781e68661aed72c93) for the critical nearest-neighbor Ising model on the cubic lattice. The three libraries share a Lake project and one [pinned statement package](lakefile.toml).

[Stress tensor](#stress-tensor) · [Ising I](#ising-i) · [Unique CFT limit](#the-unique-conformal-scaling-limit) · [Build and check](#build-and-check) · [Verification status](#verification-status)

## Stress tensor

The [joint theorem](StressTensor/IsingIII/Assembly/Main.lean#L47) starts with any critical free state. It obtains the normalized magnetic limit and constructs a single stress tensor on the magnetic vacuum space. The same field gives the lattice correlations, the magnetic pair expansion and the conformal Ward action. Its products generate all spin-flip even states and the even operator algebras of individual wedges and double cones.

```lean
import StressTensor.IsingIII.Assembly.Main

#check StressTensor.IsingIII.Assembly.from_critical
#check StressTensor.IsingIII.Assembly.from_limit
#check StressTensor.IsingIII.Assembly.exists_critical
```

Use [`from_limit`](StressTensor/IsingIII/Assembly/Main.lean#L26) when a normalized magnetic limit is already given. [`exists_critical`](StressTensor/IsingIII/Assembly/Main.lean#L60) supplies a critical state as well. The [common action](StressTensor/IsingIII/Assembly/Action.lean#L48) fixes the ten conformal motions before choosing an extension of the fields. Within each extension, one continued kernel serves both the operator product and the Ward identity.

### Statement and proof index

The 19 statements below include the lattice obstructions. Their quantifiers range over candidate currents and random variables separately from the construction of the stress field.

| Topic | Statement | Proof |
| --- | --- | --- |
| Lattice stress | [Construction](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Challenge.lean#L21) · [Moving sites](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/MovingSite/Challenge.lean#L17) | [Calibration](StressTensor/Comparator/Lattice.lean#L14) · [Mixed limit](StressTensor/IsingIII/Moving/Main.lean#L18) |
| Real time | [Locality and uniqueness](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/Challenge.lean#L16) | [Intrinsic tensor](StressTensor/IsingIII/FieldIdentity/Intrinsic.lean#L19) |
| Ward identity | [Local fields](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/Ward/Challenge.lean#L15) · [Integrable observations](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/ConformalCharge/Observable/Flow/Challenge.lean#L15) | [Action and flux](StressTensor/IsingIII/WardCharge/Observable/Local/Main.lean#L54) · [Local flow](StressTensor/IsingIII/WardCharge/Observable/Flow/Main.lean#L17) |
| Magnetic pair | [Uniform angular limit](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/OperatorProduct/Challenge.lean#L15) | [Joint OPE](StressTensor/IsingIII/OPE/Buffered/Observation/Main.lean#L21) |
| Higher spin | [Exclusion of primary currents](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/PrimaryField/Challenge.lean#L15) | [Field vanishing](StressTensor/IsingIII/PrimaryField/Main.lean#L18) |
| Spin reversal | [Even Hilbert space and local algebras](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/Generation/Challenge.lean#L15) | [Generation](StressTensor/IsingIII/Generation/Main.lean#L54) |
| Correlation data | [Lattice measurement](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Challenge.lean#L33) · [Wick decomposition](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/ThreePoint/Wick/Decomposition/Challenge.lean#L16) | [Two-point coefficient](StressTensor/Comparator/Measurement.lean#L16) · [Three-point function](StressTensor/IsingIII/TTT/Wick/Decomposition.lean#L22) |
| Exact lattice conservation | [Transfer matrix](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/StatisticalMechanics/Transfer/Challenge.lean#L12) · [Conditional identity](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/StatisticalMechanics/LocalConservation/Challenge.lean#L12) · [Scaling obstruction](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/StatisticalMechanics/LocalConservation/Scaling/Challenge.lean#L15) | [Rigidity](StressTensor/IsingIII/Conservation/Transfer.lean#L13) · [Local contact](StressTensor/IsingIII/Conservation/LocalConservation.lean#L13) · [Fine meshes](StressTensor/IsingIII/Conservation/Scaling.lean#L39) |
| Fluctuations | [Fixed rule](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Covariance/Template/Challenge.lean#L16) · [Varying rule](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Sparse/Challenge.lean#L17) | [Anti-concentration](StressTensor/IsingIII/Covariance/Template/Fixed.lean#L17) · [Sparse construction](StressTensor/IsingIII/Score/Sparse/Main.lean#L24) |
| Deformations | [Unequal stretches](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Deformation/Challenge.lean#L17) · [Smooth cylinders](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Deformation/Variation/Challenge.lean#L17) | [Local singularity](StressTensor/IsingIII/Deformation/Main.lean#L55) · [Unbounded response](StressTensor/IsingIII/Deformation/Variation/Main.lean#L26) |
| Entropy cost | [Continuum field](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Entropy/Challenge.lean#L16) · [Lattice variables](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Entropy/Challenge.lean#L28) | [Obstruction](StressTensor/IsingIII/Score/Entropy/Main.lean#L24) · [Divergence](StressTensor/IsingIII/Score/Entropy/Main.lean#L52) |

[Matching translation responses](StressTensor/IsingIII/FieldIdentity/Normalization/Main.lean#L86) fixes the real factor in the uniqueness theorem. The [long-wave formula](StressTensor/IsingIII/Covariance/Response.lean#L38) uses the same $C_T$ as the two-point function. Two further consequences concern [finite signed measures](StressTensor/IsingIII/Deformation/Variation/Signed.lean#L17) and the [sparse realization](StressTensor/IsingIII/Score/Sparse/Realization.lean#L31).

## Ising I

The labels follow the statement section of [From the 3D Lattice Ising Model to the Ising CFT. I. A Non-Gaussian Interacting Quantum Field Theory](https://hexagonmath.org/2612.02172v1). Each label links to the proposition in the pinned statement repository. The last column links to the proof under that proposition's full Lean name.

| Statement | Result | Proof | Declaration |
| --- | --- | --- | --- |
| [A₁](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L18) | A nonzero limit and its reconstruction | [Existence](IsingI/Existence.lean#L61) | [`exists_nonzero_qft_limit`](IsingI/Comparator/MagnetizationField.lean#L42) |
| [A₁′](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L25) | One limit for all variance tests | [CommonUnits](IsingI/CommonUnits.lean#L38) | [`exists_nonzero_qft_limit_all_tests`](IsingI/Comparator/MagnetizationField.lean#L49) |
| [A₂](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L36) | Reconstruction of every nonzero weak limit | [Universal](IsingI/Universal.lean#L52) | [`every_subsequential_limit_is_qft`](IsingI/Comparator/MagnetizationField.lean#L62) |
| [B₁](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L46) | A non-Gaussian limit and its reconstruction | [NonGaussian](IsingI/NonGaussian.lean#L45) | [`exists_non_gaussian_qft_limit`](IsingI/Comparator/MagnetizationField.lean#L73) |
| [B₁′](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L53) | The same non-Gaussian limit in every test unit | [CommonUnits](IsingI/CommonUnits.lean#L53) | [`exists_non_gaussian_qft_limit_all_tests`](IsingI/Comparator/MagnetizationField.lean#L80) |
| [B₂](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L64) | Non-Gaussianity of every nonzero weak limit | [Every](IsingI/Every.lean#L31) | [`every_subsequential_limit_is_non_gaussian_qft`](IsingI/Comparator/MagnetizationField.lean#L93) |
| [SM1](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/StatisticalMechanics/Challenge.lean#L15) | Two-sided bound on the bubble diagram | [Bubble](IsingI/Bubble.lean#L25) | [`square_bubble`](IsingI/Comparator/StatisticalMechanics.lean#L17) |
| [SM2](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/StatisticalMechanics/Challenge.lean#L23) | Comparison of four labeled spins at arbitrary sites | [StatisticalMechanics](IsingI/StatisticalMechanics.lean#L17) | [`four_point_comparison`](IsingI/Comparator/StatisticalMechanics.lean#L24) |
| [SM3](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/StatisticalMechanics/Challenge.lean#L32) | Uniform fourth-cumulant gap for each fixed quartet | [Gap](IsingI/Gap.lean#L31) | [`fourth_cumulant_gap`](IsingI/Comparator/StatisticalMechanics.lean#L32) |

A₁ and B₁ choose a critical free state along with a sequence, positive normalization, field law and reconstruction. A₁′ and B₁′ work for every critical free state. They fix a single tuple before the variance test is chosen. Each change of unit by $c$ multiplies the Wightman distributions by $c^n$ at order $n$. A₂ and B₂ take only weak convergence to a nonzero law on the prescribed positive mesh tending to zero. The proof supplies [measurability at each positive spacing](support/NonzeroQFT/Magnetization.lean) and keeps the original sequence.

## The unique conformal scaling limit

For every critical free state of the zero-field nearest-neighbor Ising model on the cubic lattice, a positive normalization gives a full scaling limit of the magnetization field in law and in all mixed moments. The limiting field is non-Gaussian, admits a Wightman reconstruction, and has conformally covariant correlations at distinct points. Every nonzero weak limit obtained in arbitrary positive units agrees with this field up to a unique positive multiplier. The two-point coefficient fixes that multiplier.

The [statement](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/eab1aaf83352b7f31cd5796781e68661aed72c93/QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Challenge.lean#L16) and [proof](UniqueCFT/Comparator/Unique.lean#L13) share the name `exists_unique_cft_limit`. The [interface](UniqueCFT/Model/Interface.lean) specifies the common limit. The [main proof](UniqueCFT/Model/UniqueLimit.lean) combines the [endpoint comparison](UniqueCFT/Model/AngularEndpoint.lean) with [local rigidity](UniqueCFT/Model/Report/Spatial/Hereditary.lean). The [classification argument](UniqueCFT/Limit/Classification.lean) identifies the other nonzero limits and their field units.

The original release remains available as a matched pair of [statement `617ae04`](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/617ae04d382f30973fb78be89505f12143cf7a9d) and [proof `7d14b66`](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/tree/7d14b66c2bc91ebcd5ba5d7d6dc376e5452d0fc2). The current release keeps the same theorem, proof entry and `comparator.json`.

## Build and check

Install [elan](https://github.com/leanprover/elan). Lean 4.37.0-rc1 and the dependency revisions are selected by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean -j1 Verify.lean
```

For only the joint stress theorem, use `lake build +StressTensor.IsingIII.Assembly.Main`. For every stress proof, including the separate lattice results, use `lake build +StressTensor.IsingIII.Main`.

[`Verify.lean`](Verify.lean) imports the proof modules and checks each of the 29 statement types with a Lean `example`. It also inspects 16 related theorems, including the joint construction. For all 45 names it checks the source module, reads the closed proof term, rejects unresolved placeholders and allows only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies. It rejects any import of a `Challenge` module.

## Verification status

**Native Lean.** All 29 statement types and 16 additional proof terms passed the check above against [the pinned statement revision](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/eab1aaf83352b7f31cd5796781e68661aed72c93). The statement project was built from source. The proof check used an incremental build with cached dependencies.

**Historical Comparator record.** For [proof `f181b6d`](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/tree/f181b6dd33b8ff8636f4582de44da539afe36068) against [statements `b0f8f6b`](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a), Comparator accepted the six magnetization and three statistical mechanics targets. The unique CFT run ended without a verdict. See the [earlier build instructions and run conditions](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/f339630163792719524599b8a05268244be3bf3a/README.md#verification-status) for that release. The stress proofs use the native check described here.

## Source and attribution

[IsingI](IsingI) contains the lattice and subsequential-limit arguments. [UniqueCFT](UniqueCFT) proves convergence and uniqueness in positive field units. [StressTensor](StressTensor) constructs the stress and proves its properties. [Support](support) contains shared Ising and field-theory developments, and [vendor](vendor) contains the required portions of other libraries.

* [Osterwalder–Schrader reconstruction](vendor/os-reconstruction) builds on [OSReconstruction](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697) with a Lean 4.37 port and adapters to the Schwinger and Wightman definitions. See the [license](vendor/os-reconstruction/LICENSE) and the individual source notices.
* Adaptations of [Atlas](vendor/atlas/ORIGIN), [Bochner](vendor/bochner/ORIGIN), [Hilbert6](vendor/hilbert6/ORIGIN.md), [OpenAI Math](vendor/openai-math/ORIGIN), and [OSforGFF](support/NonzeroQFT/SpectralYukawaLaplace.lean) retain their source notices and licenses. The [matrix-unit construction](UniqueCFT/Analysis/MatrixUnitSystem.lean) uses a separate excerpt from OpenAI Math under [Apache 2.0](LICENSE).
* Four adaptations of Zhongpu Qiu’s [rotation arguments](vendor/rp-rotation/ORIGIN) retain the [CC BY 4.0 license](vendor/rp-rotation/LICENSE).
