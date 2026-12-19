# Source and attribution

[IsingI](IsingI) contains the lattice and subsequential-limit arguments. [UniqueCFT](UniqueCFT) proves convergence and uniqueness in positive field units. [StressTensor](StressTensor) constructs the stress and proves its properties. [Support](support) contains shared Ising and field-theory developments, and [vendor](vendor) contains the required portions of other libraries.

* [Osterwalder–Schrader reconstruction](vendor/os-reconstruction) builds on [OSReconstruction](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697) with a Lean 4.37 port and adapters to the Schwinger and Wightman definitions. See the [license](vendor/os-reconstruction/LICENSE) and the individual source notices.
* Adaptations of [Atlas](vendor/atlas/ORIGIN), [Bochner](vendor/bochner/ORIGIN), [Hilbert6](vendor/hilbert6/ORIGIN.md), [OpenAI Math](vendor/openai-math/ORIGIN), and [OSforGFF](support/NonzeroQFT/SpectralYukawaLaplace.lean) retain their source notices and licenses. The [matrix-unit construction](UniqueCFT/Analysis/MatrixUnitSystem.lean) uses a separate excerpt from OpenAI Math under [Apache 2.0](LICENSE).
* Four adaptations of Zhongpu Qiu’s [rotation arguments](vendor/rp-rotation/ORIGIN) retain the [CC BY 4.0 license](vendor/rp-rotation/LICENSE).
