# The three-dimensional Ising model in Lean

**We put both repositories together in a rush, so their architecture is currently a complete mess and will be refactored later.**

[Statement repository](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a) · [Ising I](#ising-i) · [Unique conformal scaling limit](#the-unique-conformal-scaling-limit) · [Build and compare](#build-and-compare)

The results concern the critical nearest-neighbor Ising model on the cubic lattice in zero field. The two proof libraries share one Lake project and one [pinned set of definitions](lakefile.toml).

| Topic | Statement | Proof entry | Comparator configuration |
| --- | --- | --- | --- |
| Magnetization field | [A₁–B₂](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean) | [IsingI.Comparator.MagnetizationField](IsingI/Comparator/MagnetizationField.lean) | [Six targets](comparator/magnetization-field.json) |
| Statistical mechanics | [SM1–SM3](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/StatisticalMechanics/Challenge.lean) | [IsingI.Comparator.StatisticalMechanics](IsingI/Comparator/StatisticalMechanics.lean) | [Three targets](comparator/statistical-mechanics.json) |
| Conformal covariance | [Unique CFT limit](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Challenge.lean) | [UniqueCFT.Comparator.Unique](UniqueCFT/Comparator/Unique.lean) | [One target](comparator.json) |

## Ising I

The labels follow the statement section of [From the 3D Lattice Ising Model to the Ising CFT. I. A Non-Gaussian Interacting Quantum Field Theory](https://hexagonmath.org/2612.02172v1). Each label links to the proposition in the pinned statement repository. The last column links to the proof under that proposition's full Lean name.

| Statement | Result | Proof | Declaration |
| --- | --- | --- | --- |
| [A₁](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L18) | A nonzero limit and its reconstruction | [Existence](IsingI/Existence.lean#L61) | [`exists_nonzero_qft_limit`](IsingI/Comparator/MagnetizationField.lean#L42) |
| [A₁′](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L25) | One limit for all variance tests | [CommonUnits](IsingI/CommonUnits.lean#L38) | [`exists_nonzero_qft_limit_all_tests`](IsingI/Comparator/MagnetizationField.lean#L49) |
| [A₂](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L36) | Reconstruction of every nonzero weak limit | [Universal](IsingI/Universal.lean#L52) | [`every_subsequential_limit_is_qft`](IsingI/Comparator/MagnetizationField.lean#L62) |
| [B₁](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L46) | A non-Gaussian limit and its reconstruction | [NonGaussian](IsingI/NonGaussian.lean#L45) | [`exists_non_gaussian_qft_limit`](IsingI/Comparator/MagnetizationField.lean#L73) |
| [B₁′](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L53) | The same non-Gaussian limit in every test unit | [CommonUnits](IsingI/CommonUnits.lean#L53) | [`exists_non_gaussian_qft_limit_all_tests`](IsingI/Comparator/MagnetizationField.lean#L80) |
| [B₂](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L64) | Non-Gaussianity of every nonzero weak limit | [Every](IsingI/Every.lean#L31) | [`every_subsequential_limit_is_non_gaussian_qft`](IsingI/Comparator/MagnetizationField.lean#L93) |
| [SM1](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/StatisticalMechanics/Challenge.lean#L15) | Two-sided bound on the bubble diagram | [Bubble](IsingI/Bubble.lean#L25) | [`square_bubble`](IsingI/Comparator/StatisticalMechanics.lean#L17) |
| [SM2](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/StatisticalMechanics/Challenge.lean#L23) | Comparison of four labeled spins at arbitrary sites | [StatisticalMechanics](IsingI/StatisticalMechanics.lean#L17) | [`four_point_comparison`](IsingI/Comparator/StatisticalMechanics.lean#L24) |
| [SM3](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a/QFTModel/Ising3D/StatisticalMechanics/Challenge.lean#L32) | Uniform fourth-cumulant gap for each fixed quartet | [Gap](IsingI/Gap.lean#L31) | [`fourth_cumulant_gap`](IsingI/Comparator/StatisticalMechanics.lean#L32) |

A₁ and B₁ choose a critical free state along with a sequence, positive normalization, field law and reconstruction. A₁′ and B₁′ work for every critical free state. They fix a single tuple before the variance test is chosen. Each change of unit by $c$ multiplies the Wightman distributions by $c^n$ at order $n$. A₂ and B₂ take only weak convergence to a nonzero law on the prescribed positive mesh tending to zero. The proof supplies [measurability at each positive spacing](support/NonzeroQFT/Magnetization.lean) and keeps the original sequence.

## The unique conformal scaling limit

For every critical free state of the zero-field nearest-neighbor Ising model on the cubic lattice, a positive normalization gives a full scaling limit of the magnetization field in law and in all mixed moments. The limiting field is non-Gaussian, admits a Wightman reconstruction, and has conformally covariant correlations at distinct points. Every nonzero weak limit obtained in arbitrary positive units agrees with this field up to a unique positive multiplier. The two-point coefficient fixes that multiplier.

The [interface](UniqueCFT/Model/Interface.lean) expresses the conclusion of `exists_unique_cft_limit`. The [main proof](UniqueCFT/Model/UniqueLimit.lean) combines the [endpoint comparison](UniqueCFT/Model/AngularEndpoint.lean) with [local rigidity](UniqueCFT/Model/Report/Spatial/Hereditary.lean). The [classification argument](UniqueCFT/Limit/Classification.lean) identifies the other nonzero limits and their field units.

The original release remains available as a matched pair of [statement `617ae04`](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/617ae04d382f30973fb78be89505f12143cf7a9d) and [proof `7d14b66`](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/tree/7d14b66c2bc91ebcd5ba5d7d6dc376e5452d0fc2). The current release keeps the same theorem, proof entry and `comparator.json`.

## Build and compare

Install [elan](https://github.com/leanprover/elan) and run `lake exe cache get` from the repository root. The [manifest](lake-manifest.json) pins the statement repository at [`b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a`](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a). Build the desired module using the corresponding command.

```sh
lake build +IsingI.Comparator.MagnetizationField
lake build +IsingI.Comparator.StatisticalMechanics
lake build +UniqueCFT.Comparator.Unique
```

For independent verification, use a fresh checkout on Linux with Bubblewrap installed. Run the relevant command as an unprivileged user.

```sh
lake comparator --config comparator/magnetization-field.json
lake comparator --config comparator/statistical-mechanics.json
lake comparator --config comparator.json
```

## Verification status

* **Ising I.** The nine public proof declarations passed incremental Lean compilation. Their statement fingerprints match the challenges, and the axiom check found only `propext`, `Classical.choice` and `Quot.sound`. The proof import check found no challenge or reference module. The two new Comparator configurations await independent replay.
* **Earlier kernel check.** Lean's default kernel accepted an export of 24 results and their proof dependencies, including the nine underlying Ising I theorems. The public entries above connect those theorems to the stated definitions and quantifiers.
* **Earlier Comparator check.** An earlier run accepted 16 declarations with the default Lean kernel on macOS outside a Linux sandbox. It covered four variance-normalized field statements, eight supporting field results and four lattice results including SM2 and SM3. That run did not cover the six general and simultaneous-normalization statements or SM1 in the configurations above.
* **Unique CFT.** Independent Comparator verification of the public target remains pending.

## Source and attribution

[IsingI](IsingI) contains the lattice and subsequential-limit arguments. [UniqueCFT](UniqueCFT) builds on those results. [Support](support) contains shared Ising and field-theory developments, and [vendor](vendor) contains the required portions of other libraries.

* [Osterwalder–Schrader reconstruction](vendor/os-reconstruction) builds on [OSReconstruction](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697) with a Lean 4.37 port and adapters to the Schwinger and Wightman definitions. See the [license](vendor/os-reconstruction/LICENSE) and the individual source notices.
* Adaptations of [Atlas](vendor/atlas/ORIGIN), [Bochner](vendor/bochner/ORIGIN), [Hilbert6](vendor/hilbert6/ORIGIN.md), [OpenAI Math](vendor/openai-math/ORIGIN), and [OSforGFF](support/NonzeroQFT/SpectralYukawaLaplace.lean) retain their source notices and licenses. The [matrix-unit construction](UniqueCFT/Analysis/MatrixUnitSystem.lean) uses a [separate excerpt](license/openai-math.txt) from OpenAI Math.
* Four adaptations of Zhongpu Qiu’s [rotation arguments](vendor/rp-rotation/ORIGIN) retain the [CC BY 4.0 license](vendor/rp-rotation/LICENSE).
