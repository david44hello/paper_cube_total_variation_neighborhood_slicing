# Symmetric Convex Bodies within a Small Dimension-Free Total Variation Distance of the Cube Satisfy the Sharp Slicing Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/XDBXM.KFGSW  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25678434  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25678433

## Abstract

The sharp slicing conjecture for symmetric convex bodies says that no origin-symmetric convex body has a larger isotropic constant than the cube. Its entropy form says that a random vector Z in ℝ^n with an even log-concave density has at least the entropy of the uniform law on a parallelepiped with the same covariance. We prove both statements in a neighborhood of the cube whose size does not depend on the dimension. Let d be the infimum of the total variation distances between the law of Z and the uniform laws on centered parallelepipeds. If d ≤ δ, then the entropy of Z exceeds that of the uniform parallelepiped with the same covariance by at least c d, where δ > 0 and c > 0 are absolute constants. In this neighborhood the two entropies agree only for the uniform laws on centered parallelepipeds. No bound on the distance between the supports or the level sets is assumed. The proof estimates the second moment that is lost when a convex set K fills almost all of the cube [−1, 1]^n. This estimate needs no symmetry of K. Let n ≥ 2 and consider all origin-symmetric convex subsets of the cube that miss a given fraction a of it. The infimum of the integral of 3|x|² − n over the missing part, with respect to the uniform probability on the cube, is 2a − 4a² + O(a³) as a → 0, uniformly in n. We also prove that among all convex bodies in the cube with a given positive volume that are symmetric under every coordinate reflection, exactly the strips {x ∈ [−1, 1]^n : |x_i| ≤ s} have the largest mean squared radius. Both conjectures remain open in general.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_cube_total_variation_neighborhood_slicing/tree/main/lean

Lean 4 (`v4.37.1`) checked proofs of eight results of version 1 compared against `lean/RegistryChallenge.lean` via `lake comparator`, and `nanoda` independently verified the exported proofs. Two results need no additional hypotheses from the literature: Theorems 1.4 and 9.1. Six take cited results from two earlier papers as explicit theorem hypotheses (assumed rather than proved in this package): Theorems 1.1, 1.2, 1.3, and 11.1 and Corollary 10.2 take the [midpoint and section transport lemmas](https://doi.org/10.5281/zenodo.25675795), and Theorem 1.5 takes the [local slicing estimate](https://doi.org/10.5281/zenodo.25671062). In the compared declarations those inputs apply to each conditional statement in full; the sharpness examples in Theorems 1.5 and 11.1 also have separate library proofs independent of those inputs. There are no custom axioms (only Lean's three standard axioms). Details are in [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv).

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_cube_total_variation_neighborhood_slicing/

## Contents

- `paper/cube_total_variation_neighborhood_slicing_v1.pdf`: the paper (v1, 25 pages).
- `paper/cube_total_variation_neighborhood_slicing_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`: repository license and source/upstream notices.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean 4 proofs and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Earlier permissions for the thirteen shared entropy files listed in [`NOTICE`](NOTICE) (CC-BY-NC-SA-4.0 from revision `ca690d35`) and upstream Apache-2.0 terms for third-party excerpts in `lean/CubeTV/Brunn/` and `lean/LogConcaveEntropy278/Port/` remain in force; see [`NOTICE`](NOTICE), [`lean/NOTICE`](lean/NOTICE), and `lean/licenses/`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_cube_total_variation_neighborhood_slicing/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_cube_total_variation_neighborhood_slicing/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (110 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 08:33:05 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 08:33 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:20:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981811** (`2026-12-27 07:59:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
