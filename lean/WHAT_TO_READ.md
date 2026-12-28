# Reading Guide: Lean 4 Formalization

Theorem numbers as in version 1 of *Symmetric Convex Bodies within a Small Dimension-Free Total Variation Distance of the Cube Satisfy the Sharp Slicing Conjecture* (Zenodo 25678434).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

The library uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.37.1) for analysis, measure theory, convexity and linear algebra. The two input propositions below collect three results from the literature. The first lemma uses some finite bound on the midpoint density. The second allows any common upper bound on the covariance operator norms. The witnesses test the geometric predicates. They do not prove the cited results.

## Structure of the Library

- `CubeTV/Defs/Basic.lean`: Core definitions (`cube`, `vol`, `unif`, `ConvexBody`, `SymmBody`, `parallelotope`, `EvenLogConcave`, `entropy`, `generalCov`, `gap`, `isotropicConstant`, `tv`, `tvMeas`, `distCube`, `volFrac`, `missingFrac`, `missingTrace`, `condMissingProb`, `Unconditional`, `coordStrip`, `BlockInvariant`, `blockNeg`, `distBlock`, `IsIntervalDiamondProduct`, `bmDist`) and explicit `Prop` hypotheses for three results from two earlier papers (`Inputs.Goel278G` = Lemmas 3.1 and 4.1 of Zenodo 25675795; `Inputs.Goel278D_Local` = Theorem 1.1 of Zenodo 25671062). There are no custom axioms.
- `CubeTV/Defs/Witnesses.lean`: Non-vacuity witnesses (`cube_symmBody`, `cube_evenLogConcave`, `strip_half_witness`) confirming that the core predicates are inhabited by the unit cube and agree with standard geometric quantities.
- `CubeTV/Inputs/Published.lean`: Re-exports the external cited hypotheses from `CubeTV.Defs.Basic`.
- `CubeTV/Paper/Statements.lean`: All eight main theorem and corollary statements (`theorem_1_1`, `theorem_1_2`, `theorem_1_3`, `theorem_1_4`, `theorem_1_5`, `theorem_9_1`, `corollary_10_2`, `theorem_11_1`), matching `RegistryChallenge.lean`.

## Proof Modules by Paper Section

| Paper Section | Result | Lean Module(s) |
| --- | --- | --- |
| §2 | Marginals and face strips (linear invariance, TV-to-overlap, scalar marginals, face-strip decomposition) | `Foundations.lean`, `LinearInvariance.lean`, `ScalarMarginals.lean`, `FaceStrips.lean` |
| §3 | How much the centroid moves under conditioning | `CentroidMoveAux.lean`, `CentroidMoveAux2.lean` through `CentroidMoveAux5.lean`, `CentroidMove.lean` |
| §4 | A first lower bound near full volume | `WeakLower.lean` |
| §5 | Improving the coefficient by a random restriction (and Theorem 1.3) | `RandomRestrict.lean` |
| §6 | Approximating the missing heights by affine functions | `AffineFit.lean` |
| §7 | Removing the exterior | `Outside.lean` |
| §8 | Fitting the parallelepiped (and Theorem 1.2) | `RowFitBody.lean` |
| §9 | Fitting a parallelepiped invariant under a finite group (Theorem 9.1 and converse `isIntervalDiamondProduct_parallelotope`) | `RowNormTV.lean`, `GroupFit.lean` |
| §10 | Distances under the cube lift (Theorem 1.1 and Corollary 10.2) | `CubeLift.lean` |
| §11 | The sharp second term under central symmetry, an exact example, and the uniform estimate for the infimum (Theorem 11.1) | `SecondTerm.lean`, `SecondExample.lean`, `../Paper/Statements.lean` |
| §12 | The sharp comparison with a strip (Theorem 1.4) | `Strip1D.lean`, `StripND.lean` |
| §13 | Trace in a single block and the sharpness example for exponent 2 in Theorem 1.5 | `BlockFinite.lean`, `BlockSharpness.lean` |
| §14 | Trace bounds under conditioning and the lower bound in Theorem 1.5 | `BlockCondition.lean` |

For the body estimate, `Outside.lean` controls the error from removing the exterior. In the positive-distance case in dimension at least two, the proof rescales the body diagonally and intersects it with the cube. `RowFitBody.lean` combines the resulting estimate with the fit by rows. `CubeLift.lean` then uses the body estimate and the invariant fit to prove the entropy bound for even log-concave densities.

The modules in the table are under `CubeTV/Proofs/`. Section 3 first controls one-dimensional marginals and affine regression. The argument in `CentroidMoveAux5.lean` integrates the Hessian of a smoothed negative log density along segments joining quantiles. The resulting bound on a two-coordinate determinant controls the covariances in `CentroidMove.lean`.

The classification in Theorem 9.1 combines `theorem_9_1_proof` with `isIntervalDiamondProduct_parallelotope`. Corollary 10.2 uses invariance of the probability law under each block negation. For the infimum in Theorem 11.1, closure preserves the missing fraction and trace of a convex subset. Positive volume supplies nonempty interior, so the lower bound for convex bodies applies. The example supplies the upper bound and shows the set of traces is nonempty.

## External Inputs and Third-Party Code

- `CubeTV.Inputs.Goel278G` packages the one-dimensional case of Lemma 3.1 at exponent two and the centered transport and midpoint bounds in Lemma 4.1 of D. Goel (Zenodo 25675795, 2026). Lemma 4.1 uses Z. Song and X. Zhang (arXiv:2610.01447v3, Theorem 6.1) through that paper.
- `CubeTV.Inputs.Goel278D_Local` states Theorem 1.1 of D. Goel (Zenodo 25671062, 2026), independent of Song–Zhang. The compared declaration for Theorem 1.5 takes this input for the entire conjunction. The compared declaration for Theorem 11.1 likewise takes `Goel278G` for the entire conjunction. In the library, `theorem_1_5_sharpness` and `theorem_11_1_example` prove the examples separately with no cited inputs.
- `CubeTV/Brunn/` vendors Prékopa–Leindler and Brunn–Minkowski excerpts from `EllipticRegularityLean` (Apache-2.0, `licenses/LICENSE.elliptic`).
- `LogConcaveEntropy278/` vendors Gaussian maximum entropy and convex geometry excerpts from `formal-papers-2026`, `formal-papers`, and `TauCeti` (Apache-2.0, `THIRD_PARTY_LogConcaveEntropy278.md`).

## Entropy and moments

Theorem 1.1 uses `exists_logLaw_ae_eq` in `CubeLift.lean` to work with an upper semicontinuous representative equal almost everywhere to the given density. In `LogConcaveEntropy278/LogConcave.lean`, `LogLaw.moments` gives finite second moments and `LogLaw.law` supplies integrability of the density and of its product with its logarithm. The coordinate and centered-product estimates are in `LogConcaveEntropy278/Affine.lean` (`integrable_coord` and `integrable_shifted_mul`). Changing the representative on a null set preserves these integrals. Corollary 10.2 applies Theorem 1.1 to a law with additional symmetries.

## Verification Checks

- **Lean 4 (`v4.37.1`)**: Checks the proof terms in the library. `PrintAxioms.lean` lists the types and dependencies of all eight theorems. The expected axiom set is `[propext, Classical.choice, Quot.sound]` for every theorem in `CubeTV.Paper.Statements`.
- **Comparator (`lake comparator`)**: Confirms that the library imported by `RegistrySolution.lean` proves the exact theorem statements written with open bodies in `RegistryChallenge.lean`, with no forbidden axioms or definition mismatches.
- **nanoda** independently checks the proof terms exported by Comparator. The bundled checker in Lean 4.37.1 is version 0.4.31. A separate installation of version 0.4.32 runs the same checking algorithm.
- **leanchecker** replays compiled modules with Lean’s native kernel. `RegistryChallenge.lean` has eight open proof bodies by design. Only the solution and its imports supply proofs.

Copyright (C) Dave Goel 2026–now. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE) for the terms and the earlier permissions for shared code.
