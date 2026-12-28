<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Lean proves eight results. Two need no additional hypotheses from the literature. Six take named results from two earlier papers as explicit hypotheses. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs have the stated types. | Passed |
| nanoda | An independent kernel checked the proofs exported by Comparator. | Passed |
| Comparator | The theorems proved match the separately stated Lean theorems. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_cube_total_variation_neighborhood_slicing/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Symmetric Convex Bodies within a Small Dimension-Free Total Variation Distance of the Cube Satisfy the Sharp Slicing Conjecture

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_cube_total_variation_neighborhood_slicing).

## What is proved

In dimension `n >= 1`, write `Q_n = [-1, 1]^n`. For a convex body `K`, write `vol(K)` for its Lebesgue volume and `unif(K)` for its uniform probability density. If `X` is uniform on the cube and `K` is a convex subset, then `p = vol(K) / 2^n`, `a = 1 - p`, and the missing trace is `T = E[(3 |X|^2 - n) 1_{X not in K}]`. A coordinate strip `coordStrip i p` consists of the points in the cube with `|x_i| <= p`.

For an even log-concave probability density `f`, `h(f)` denotes differential entropy with natural logarithms. Write `gap(f) = 2 h(f) - n log 12 - log det Cov(f)`, twice the entropy excess relative to a uniform parallelepiped with the same covariance. The isotropic constant is `L_K = (det Cov(unif K))^(1/(2n)) / vol(K)^(1/n)`.

The distance `distCube(f)` is the infimum of the total variation (TV) distances to uniform laws on centered parallelepipeds. For a coordinate partition `B`, `distBlock(B, f)` restricts this infimum to images of the cube by invertible linear maps commuting with the negation of each block. Constants `c, C, delta_0, tau` and neighborhood thresholds are positive and dimension independent. They may differ between results. The constant `c_r` depends only on `r`.

| Statement | Conclusion | External inputs |
| --- | --- | --- |
| Theorem 1.1 (`CubeTV.Paper.theorem_1_1`) | Dimension-free TV neighborhood entropy stability `c * distCube(f) <= gap(f)` for even log-concave probability densities `f` with `distCube(f) <= delta`, and `gap(f) = 0` iff `f` is a.e. uniform on a centered parallelepiped. | A |
| Theorem 1.2 (`CubeTV.Paper.theorem_1_2`) | Dimension-free TV neighborhood sharp slicing `L_K <= 1 / sqrt(12)` for origin-symmetric convex bodies `K` with `distCube(unif K) <= delta`, with `-2 n log(sqrt(12) L_K) = gap(unif K) >= c * distCube(unif K)` and `L_K = 1 / sqrt(12)` iff `K` is a centered parallelepiped. | A |
| Theorem 1.3 (`CubeTV.Paper.theorem_1_3`) | Nonsymmetric near-full-volume lower bound `T >= 2 a - C a^(9/8)` for every convex subset `K` of `Q_n`, and the stronger bound `T >= (2 + c) a` when all 1D conditional missing probabilities are a.e. at most `tau`. | A |
| Theorem 1.4 (`CubeTV.Paper.theorem_1_4`) | Sharp coordinate-strip maximizer `3 * meanSqRadius K <= n - 1 + p^2` (equivalently `p (1 - p^2) <= T`) for every coordinate-reflection-invariant convex body `K` in `Q_n`, with equality iff `K = coordStrip i p` for some coordinate `i`. | None |
| Theorem 1.5 (`CubeTV.Paper.theorem_1_5`) | Block-reflection trace lower bound `c_r p^2 (1 - p) <= T` for every integer `r >= 1`, every partition into nonempty blocks of size at most `r`, and every convex body `K` in `Q_n` invariant under negating each block separately, plus sharpness of exponent `2` for every `r >= 2`, shown by examples with arbitrarily small `p > 0` and `T <= C p^2`. | B for the whole compared statement |
| Theorem 9.1 (`CubeTV.Paper.theorem_9_1`) | In every positive dimension, if a probability law invariant under a finite group of invertible linear maps is within delta in total variation of the uniform law on a centered parallelepiped, it is within C delta of the uniform law on an invariant centered parallelepiped, for absolute C, delta_0 > 0 and 0 <= delta <= delta_0. For coordinate signs the invariant centered parallelepipeds are exactly products of centered intervals of positive length and two-dimensional diamonds of positive radii on disjoint sets covering all coordinates. | None |
| Corollary 10.2 (`CubeTV.Paper.corollary_10_2`) | Block-sign-invariant entropy stability `c * distBlock(B, f) <= gap(f)` for every partition into nonempty blocks and every even log-concave probability density whose law is invariant under separate block negations with `distBlock(B, f) <= delta`. | A |
| Theorem 11.1 (`CubeTV.Paper.theorem_11_1`) | Second-order trace lower bound `2 a - 4 a^2 + c * distCube(unif K) - C a^3 <= T` for origin-symmetric convex bodies `K` in `Q_n`, and examples with `missingFrac K = a` and `missingTrace K = 2 a - 4 a^2` for all `n >= 2` and `0 < a < 1/4`. For those `n, a`, the infimum of `T` over symmetric convex subsets of the cube at missing fraction `a` lies between `2 a - 4 a^2 - C a^3` and `2 a - 4 a^2` for an absolute `C > 0`. | A for the whole compared statement |

## What is assumed

The following cited results are explicit hypotheses defined in [Basic.lean](CubeTV/Defs/Basic.lean) and re-exported by [Published.lean](CubeTV/Inputs/Published.lean).

- **A (`CubeTV.Inputs.Goel278G`)** uses the one-dimensional, squared-error specialization of Lemma 3.1 and the centered transport and midpoint bounds of Lemma 4.1 of D. Goel, *A nearly uniform cube projection carries the sharp slicing bound from the sections to the whole symmetric convex body*, Zenodo 25675795 (2026). Lemma 4.1 relies on Theorem 6.1 of Z. Song and X. Zhang (arXiv:2610.01447v3) via that paper. Song–Zhang is an indirect dependency only.
- **B (`CubeTV.Inputs.Goel278D_Local`)** uses Theorem 1.1 of D. Goel, *The cube locally maximizes the isotropic constant among origin-symmetric convex bodies*, Zenodo 25671062 (2026). Independent of Song–Zhang.

Theorems 1.4 and 9.1 use no cited inputs. In the compared declarations the input B applies to both parts of Theorem 1.5, and A applies to all three parts of Theorem 11.1. Two separate library theorems, `theorem_1_5_sharpness` in `BlockSharpness.lean` and `theorem_11_1_example` in `SecondExample.lean`, prove the examples without either input. The cited inputs are not proved here. The formalization covers the eight statements in the table. It does not attempt to formalize every intermediate lemma or remark in the paper. Every theorem uses only Lean's three standard axioms.

The [reading guide](WHAT_TO_READ.md) maps each section of the paper to its Lean proof file and details the inputs and checks. [Basic.lean](CubeTV/Defs/Basic.lean) defines all mathematical objects, and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the eight compared declarations.

## How to verify

Install [Elan](https://github.com/leanprover/elan). From this folder run

```sh
lake exe cache get && lake build && lake env lean PrintAxioms.lean
```

The project pins Lean and Mathlib `v4.37.1`. The final command prints each theorem's type and axiom list. For each of the eight results the expected list contains only the three standard axioms.

For the separate statement comparison, from the same folder run

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config=comparator.json
```

The comparator checks the library imported by [RegistrySolution.lean](RegistrySolution.lean) against the open theorem statements in [RegistryChallenge.lean](RegistryChallenge.lean), ending with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. The original Lean work and documentation in this copy are available under [CC-BY-NC-SA-4.0](../LICENSE).

Earlier permissions for the shared entropy files listed in the [repository notice](../NOTICE) remain in force. Third-party excerpts in `CubeTV/Brunn/` and `LogConcaveEntropy278/Port/` retain their separate upstream terms as documented in [NOTICE](NOTICE) and [THIRD_PARTY_LogConcaveEntropy278.md](THIRD_PARTY_LogConcaveEntropy278.md).
