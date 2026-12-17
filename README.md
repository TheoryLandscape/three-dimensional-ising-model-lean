# The unique conformal scaling limit of the three-dimensional Ising model

[Statement](https://github.com/TheoryLandscape/three-dimensional-ising-model/blob/617ae04d382f30973fb78be89505f12143cf7a9d/QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Challenge.lean) · [Proof](UniqueCFT/Model/UniqueLimit.lean) · [Theorem in the challenge namespace](UniqueCFT/Comparator/Unique.lean)

For every critical free state of the zero-field nearest-neighbor Ising model on the cubic lattice, a positive normalization gives a full scaling limit of the magnetization field in law and in all mixed moments. The limiting field is non-Gaussian, admits a Wightman reconstruction, and has conformally covariant correlations at distinct points. Every nonzero weak limit obtained in arbitrary positive units agrees with this field up to a unique positive multiplier. The two-point coefficient fixes that multiplier.

**Verification status.** The Lean proof source is available. Independent comparator verification of the main theorem is pending.

## Read the proof

The sole target is `exists_unique_cft_limit`. The [interface](UniqueCFT/Model/Interface.lean) expresses the conclusion using the definitions in the [statement repository](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/617ae04d382f30973fb78be89505f12143cf7a9d). The [main proof](UniqueCFT/Model/UniqueLimit.lean) combines the [endpoint comparison](UniqueCFT/Model/AngularEndpoint.lean) with [local rigidity](UniqueCFT/Model/Report/Spatial/Hereditary.lean). The [classification argument](UniqueCFT/Limit/Classification.lean) identifies the other nonzero limits and their field units.

## Build and compare

Install [elan](https://github.com/leanprover/elan). From the repository root, use the pinned Lean toolchain and package revisions.

```sh
lake exe cache get
lake build +UniqueCFT.Comparator.Unique
```

For independent verification, use a fresh checkout on Linux with Bubblewrap installed. Run as an unprivileged user.

```sh
lake comparator --config comparator.json
```

The [configuration](comparator.json) names one theorem. The proof imports definitions independently of the challenge. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Source and attribution

The [support](support) directory contains earlier Ising results and the definitions used in their proofs. The [vendor](vendor) directory contains the portions of other libraries needed for this theorem.

* [Osterwalder–Schrader reconstruction](vendor/os-reconstruction) builds on [OSReconstruction](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697) with a Lean 4.37 port and adapters to the Schwinger and Wightman definitions. See the [license](vendor/os-reconstruction/LICENSE) and the individual source notices.
* Adaptations of [Atlas](vendor/atlas/ORIGIN), [Bochner](vendor/bochner/ORIGIN), [Hilbert6](vendor/hilbert6/ORIGIN.md), [OpenAI Math](vendor/openai-math/ORIGIN), and [OSforGFF](support/NonzeroQFT/SpectralYukawaLaplace.lean) retain their source notices and licenses. The [matrix-unit construction](UniqueCFT/Analysis/MatrixUnitSystem.lean) uses a [separate excerpt](license/openai-math.txt) from OpenAI Math.
* Four adaptations of Zhongpu Qiu’s [rotation arguments](vendor/rp-rotation/ORIGIN) retain the [CC BY 4.0 license](vendor/rp-rotation/LICENSE).
