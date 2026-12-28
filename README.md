# Symmetric Convex Bodies within a Small Dimension-Free Total Variation Distance of the Cube Satisfy the Sharp Slicing Conjecture

Dave Goel · [Paper, version 1](https://doi.org/10.5281/zenodo.25678434) · [All versions](https://doi.org/10.5281/zenodo.25678433)

## What is in this repository

The `lean/` folder contains eight statements, their proofs, the comparison settings and instructions for checking the proofs. The claim map in `lean/CLAIM_MAP.tsv` pairs each result with its Lean name.

Theorems 1.4 and 9.1 need no additional literature hypotheses. Six statements take cited results as explicit hypotheses.

- Theorems 1.1, 1.2, 1.3 and 11.1 and Corollary 10.2 take the [midpoint and section transport lemmas](https://doi.org/10.5281/zenodo.25675795) as `Goel278G`.
- Theorem 1.5 takes the [local slicing bound](https://doi.org/10.5281/zenodo.25671062) as `Goel278D_Local`.

These inputs are not proved here. The cited inputs apply to each compared statement in full. The examples in Theorems 1.5 and 11.1 have separate proofs that need neither input.

## Verification

With [Elan](https://github.com/leanprover/elan), Bash and Python 3 installed, run the following command at the repository root.

```sh
bash lean/scripts/check.sh
```

The script builds the library and both comparison modules, checks the axiom reports for the eight results and runs Comparator. The eight open proofs in `RegistryChallenge.lean` specify the targets. The solution imports the proofs from the library. On success Comparator prints `Your solution is okay!`.

## License

Copyright (C) Dave Goel 2026–now. The original Lean work and documentation in this copy are licensed under [CC-BY-NC-SA-4.0](LICENSE). Third-party excerpts retain their upstream terms. [NOTICE](NOTICE) lists the sources, changes and license texts.
