# Review and sources for the Klee–Tricot conjecture on flats in tilings

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3453)

## Exact target

V. Klee and C. Tricot, [*Locally countable plump tilings are flat*](https://doi.org/10.1007/BF01457365), Math. Ann. 277 (1987), 315–325. The conjecture is on [p. 324 of the free scan](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0277/LOG_0026.pdf):

> If $`s`$ is a positive integer, $`\mathscr C`$ is a countable convex tiling of a complete metric linear space of dimension $`\geqq s`$, and $`\dim\mathrm{supp}_pC\leqq s`$ whenever $`C\in\mathscr C`$ and $`p\in\partial C`$, then each member of $`\mathscr C`$ contains a flat of codimension $`\geqq s`$ in $`X`$.

As printed, the conclusion is trivial, because a point is a flat of codimension $`\dim X\ge s`$. We read the last inequality as $`\leqq s`$. This is an inference and not a documented erratum. It rests on the two cases that the authors call known. Their Corollary 3.2 for $`s=1`$ and the polyhedral structure of locally finite tilings of $`\mathbb R^d`$ both give codimension at most $`s`$. Both reviewers looked at the scan and agree with this reading.

[Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/klee-tricot-flats/PROOF.md) decides the corrected conjecture for every $`s`$ and every complete metric linear space.

## Proof review

An OpenAI Codex session that took no part in the work read the [first complete version](https://github.com/1337isnot1337/solved-conjectures/blob/e6e886687afbc80853fe1b1add9065d0423af296/research/klee-tricot-flats/PROOF.md) (Git blob `f1941919f00128829940282e955732f605ac2bae`) by hand and found no gap. It checked these points.

- The cone of a product is the product of the cones, so the dimensions add.
- The maximal dyadic cubes fill the open set, and the bound on $`j`$ allows exactly the stated induction.
- Independent functionals give a finite-dimensional section of $`\pi`$, so $`\pi`$ is open and the interiors are as claimed.
- Every supporting functional of a preimage factors through $`\pi`$, and a flat in the preimage of a bounded tile lies in a translate of $`\ker\pi`$.
- The gauge argument in part (a) does not need local convexity.

Three things were changed at its suggestion. The case $`s=1`$ now says why each boundary point has a supporting functional and why the tiles are plump. The correction of the printed inequality is called an inference. The paper is credited for filling the complement of a closed packing by cubes. A second reviewer, a separate Claude session, read Proposition 2, the preimages under $`\pi`$ and part (a) of the same version and also found no error. The [current text](https://github.com/1337isnot1337/solved-conjectures/blob/5ba752b6f1657acc3d5b3981de412842fb121847/research/klee-tricot-flats/PROOF.md) contains these changes. After that only the label of the conjecture and a note below it were changed, so that the "at most" reading is visible at the start.

Part (a) for $`s=1`$ uses Corollary 3.2 of the paper, which we did not prove again. The later [Lean proof](FORMALIZATION.md) proves this case directly.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Earlier work

- Klee and Tricot already note on p. 315 that "without local finiteness no limitation can be placed on the shape of an individual tile in a tiling of $`R^d`$", because every packing with a closed union can be completed to a tiling by cubes. So the tiling of the plane by a disc and squares is theirs. The new steps are to multiply by a line and to cut only the round column.
- Nielsen, *Singular points of a convex tiling*, [Math. Ann. 284 (1989), 601–616](https://doi.org/10.1007/BF01443354), and Klee, Maluta and Zanco, *Uniform properties of collections of convex bodies*, [Math. Ann. 291 (1991), 153–177](https://doi.org/10.1007/BF01445197), study related tilings. The parts that we read do not treat the conjecture.

## Search for earlier resolutions

The author searched first. A separate Claude session, which took no part in the work, then searched independently. Neither found an earlier resolution. The searches covered these places on 27 December 2026.

- The papers that cite the 1987 paper: 11 on Semantic Scholar and 9 on OpenAlex.
- The scans of Klee–Tricot, of Nielsen’s 1989 paper (introduction and last section) and of Klee, Maluta and Zanco (introduction and the section on tilings), and the zbMATH reviews of Nielsen’s papers of 1990 and 1993.
- The texts of [2505.04267](https://arxiv.org/abs/2505.04267), [2604.15092](https://arxiv.org/abs/2604.15092) and [2609.29279](https://arxiv.org/abs/2609.29279) on tilings of Banach spaces.
- arXiv, DataCite, Crossref, web search, GitHub issues and code, and the issues and branches of this repository.

**Limits.** We did not open [Nielsen’s paper of 1990](https://doi.org/10.1007/BF00147605) beyond its zbMATH review, Gruber’s paper of 1995 or the papers of Fonf, Pezzotta and Zanco of 1997 and 2000. MathSciNet was not available. A bounded search cannot prove that no other solution exists.
