# The three-dimensional Ising model in Lean

**We put both repositories together in a rush, so their architecture is currently a complete mess and will be refactored later.**

---

## Critical state

Consider the nearest-neighbor ferromagnetic Ising model on $\mathbb Z^3$ at zero field and critical inverse temperature $\beta_c$.

* The free cubes centered at the origin converge locally to a unique spin law $\nu$.
* The law $\nu$ is translation invariant and is the only Gibbs state, even among laws with no prescribed symmetry.

## Magnetization field

With a suitable positive normalization, the magnetization converges in law and in all mixed moments to a **non-Gaussian conformal field**. Its two-point function is $|x-y|^{-2\Delta_\sigma}$. The limit holds through all positive lattice spacings tending to zero. Every other nonzero scaling limit differs by a unique positive field factor.

* **A₁** A nonzero scaling limit reconstructs a Wightman theory in $2+1$ dimensions.
* **A₁′** One sequence and one field law work for every nonzero nonnegative Schwartz test used to set the variance.
* **A₂** Every nonzero weak limit admits reconstruction in its original units along the same sequence.
* **B₁, B₁′, B₂** In each case the field is non-Gaussian, its fourth cumulant is strictly negative on every quartet of nonzero nonnegative tests, and its truncated Wightman four-point function is nonzero.

## Stress tensor

A tensor built from the spins in a $3\times3\times3$ block has a unique pair of positive calibration constants. Its mixed correlations converge even when the lattice sites move toward distinct continuum points. Two-spin and four-spin correlations determine $\Delta_\sigma$ and the stress coefficient $C_T$.

**One stress tensor $T$ on the magnetic vacuum space satisfies all of the following.**

* $T$ is local, symmetric, traceless and conserved. Every admissible local stress tensor is a real multiple of $T$.
* The conformal Ward identity holds for local fields. A bounded observable in a separating annulus gives the response of integrable magnetic observables.
* The angular dependence of a close spin pair recovers $T$ uniformly in direction, with the same continuation used for the Ward identity.
* Stress products generate the entire spin-flip even subspace and the even local algebras of wedges and double cones.
* The theory has no nonzero conserved primary current of integer spin $\ell\ge3$.
* The separated three-point function of $T$ has a unique decomposition into the free real scalar and Majorana structures, with $n_B+n_F=32\pi^2 C_T/3$.

## Lattice estimates

* **SM1** The bubble sum $B_R$ is comparable to $\chi_R^2/R^3$ uniformly for integer radii $R\ge1$.
* **SM2** For any four sites, including coincident sites, $-\kappa_4/2$ is comparable to the smallest product of two-point functions over the three pairings.
* **SM3** For four fixed nonzero nonnegative tests, the variance-normalized fourth cumulant stays strictly below zero by a uniform gap at small lattice spacing.

## Conservation and fluctuations

* A finite-range sum intertwining a sufficiently large periodic transfer matrix with a nonzero multiple of itself is scalar. It vanishes unless the multiplier is one.
* Exact conditional conservation forces zero response to relative translations. This persists under arbitrary rescaling when the physical range tends to zero.
* For fixed local stress rules with the prescribed two-point limit, shear probes have variance of order $a^{-3}$ and escape every bounded interval uniformly in its center.
* A mesh-dependent local rule can preserve separated mixed correlations while compactly tested sums vanish with probability tending to one.

## Local deformations

* Unequal directional stretches give mutually singular magnetic laws in every neighborhood of the point, even after smooth positive reweighting of the field.
* Every nonzero smooth compactly supported displacement has unbounded response on smooth cylinder functions of supremum norm at most one.
* For each such displacement, no centered $L\log L$ random variable represents all two-spin responses. The $L\log L$ cost of any centered lattice realization diverges.
