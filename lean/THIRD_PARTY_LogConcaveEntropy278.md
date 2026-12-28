# Sources and notices for LogConcaveEntropy278
## version 1.00 — 20261227__13::41 ET. Origins, modifications and license texts for the entropy, Gaussian and convexity results.

The source files in `LogConcaveEntropy278/Port/` contain selected declarations from three projects. Each includes its origin. We extracted the dependencies of the Gaussian maximum entropy theorem, the density expression for entropy and two facts about convex sets. We adjusted imports, removed unrelated declarations and module overviews, and qualified some names for Lean 4.37.1. The real-valued entropy and application interfaces are separate files.

| Folder under Port | Upstream revision | Terms |
| --- | --- | --- |
| Papers | [Google DeepMind formal-papers-2026, arXiv 2605.04246](https://github.com/google-deepmind/formal-papers-2026/tree/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2605.04246) | [Apache 2.0](licenses/Apache-2.0.txt) |
| PaperLib | [Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers/tree/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7) | [Apache 2.0](licenses/LICENSE.paperlib) |
| TauCeti | [The Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) | Copyright (c) 2026 The Tau Ceti contributors. [Apache 2.0](licenses/LICENSE.tauceti) |

The source attribution in `Measures.lean` and `Setup.lean` credits Haruto Nakashima, Siddhartha Ganguly and Kenji Kashima, [Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian Distributions](https://arxiv.org/abs/2605.04246), copyright 2026 the authors. The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Their work was translated into Lean by the upstream formalization. We adapted the selection as described above and simplified a proof step for the Gaussian entropy formula. No endorsement is implied. The original notices remain in the source files.

The dependency revisions come from the Lean 4.37.0 release of PaperLib and its matching TauCeti. The four files for convex sets, balls, normed modules and ordered fields were extracted separately from that same TauCeti dependency. The Gaussian theorem itself comes from the Lean 4.36.0 paper project. The final build uses Mathlib v4.37.1 and the included source excerpts.
