# Building and checking the proofs

Install [elan](https://github.com/leanprover/elan). Lean 4.37.0-rc1 and the dependency revisions are selected by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean -j1 Verify.lean
```

## Theorem entry points

* `IsingI.Gibbs.Main` proves existence of the critical free state and uniqueness among all Gibbs states.
* `StressTensor.IsingIII.Assembly.Theorem` proves `RealTime.exists_joint_stress_tensor`. The theorem `IsJointStressTheory.components` gives the five conclusions for those same objects.
* `StressTensor.IsingIII.Assembly.from_critical` starts from an arbitrary critical free state. It also constructs the normalized magnetic field and recovers the coefficients of the stress three-point function.
* `StressTensor.IsingIII.Main` imports the stress results, including the five individual real-time proofs from the preceding release.

To build a single module, use `lake build +IsingI.Gibbs.Main` or `lake build +StressTensor.IsingIII.Assembly.Theorem`.

## Native Lean verification

The [statement revision](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/ef23ff3da5ab5e87084a3d694f97f04a5c5c75c0) is pinned in both the Lake configuration and the manifest. The statement project built from source. The proof check used the pinned inputs and an incremental build with cached dependencies.

`Verify.lean` applies a proof to the complete type of each of the 27 statements. It checks those proofs and 22 further terms, including the five earlier real-time results and the projection from the joint theorem. All 49 terms passed the checks for their defining modules, closed proofs and axiom dependencies. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The check rejects imports of any `Challenge` module.

## Earlier releases

The original release remains available as a matched pair of [statement `617ae04`](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/617ae04d382f30973fb78be89505f12143cf7a9d) and [proof `7d14b66`](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/tree/7d14b66c2bc91ebcd5ba5d7d6dc376e5452d0fc2). The current release keeps the same theorem, proof entry and `comparator.json`.

**Historical Comparator record.** For [proof `f181b6d`](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/tree/f181b6dd33b8ff8636f4582de44da539afe36068) against [statements `b0f8f6b`](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/b0f8f6bde4bb6f4f52c6f8f40a605cdbad8f9c8a), Comparator accepted the six magnetization and three statistical mechanics targets. The unique CFT run ended without a verdict. See the [earlier build instructions and run conditions](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/f339630163792719524599b8a05268244be3bf3a/README.md#verification-status) for that release. The stress proofs use the native check described here.
