# Scope, sources and author audit

[Statement and proof map](README.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1379)

## Target and attribution

[Erdős, Herzog and Piranian, Problem 13, p. 143 (1958)](https://users.renyi.hu/~p_erdos/1958-05.pdf#page=19) is the fixed-diameter distance product problem. For even orders the regular polygon already fails. Here we consider the predicted shape of the actual optimizers in [Cambie, Decadt, Dong, Hu and Tang, arXiv:2603.07088v1, Conjecture 4(ii)–(iii)](https://arxiv.org/pdf/2603.07088v1#page=4). Their Theorem 1 restricts the graph to a caterpillar or a unicyclic graph. The result here rules out the first option and proves that every active multiplier is positive at $`n\ge1600`$. The precise cycle length, the attachment pattern and the symmetries for general even orders are outside this conclusion.

The [earlier repository argument](https://github.com/1337isnot1337/solved-conjectures/blob/41f872f988379833fa0efb09b66a58d9ee5d5219/research/erdos-1045-even/tree-instability.md) gave the threshold 100,000 using signed radial velocities. We retain its [graph and multiplier setup](graph.md). The [two motions](https://github.com/1337isnot1337/solved-conjectures/commit/7d7e0d2e108d6f621ee33a23b756f1790db36af8) and [Fourier estimate](https://github.com/1337isnot1337/solved-conjectures/commit/fc4282ef65defa8639d5fdc5303986d8a2b98981) are the 12 December continuation in the same project.

## External input and nearby results

- [Boyang Hu, Theorem 1.1, version 278303fa](https://github.com/Rogerhu12/Erdos1045/blob/278303faeaad3d74b9e6eac8a82e2fe51e390a28/paper/Erdos1045.pdf) gives the full structure and uniqueness for even $`n\ge2^{10^{120}}`$. Our argument addresses the weaker graph and multiplier conclusions at a smaller explicit cutoff. It does not require his eventual classification.
- [Liu's finite-order result](https://doi.org/10.5281/zenodo.23433568) treats 6, 7, 8 and 9. [An asymptotic lower bound](https://doi.org/10.5281/zenodo.24987327) concerns the value of the objective, leaving the graph of every maximizer undetermined.
- [Puniru, version 1, 12 December 2026](https://github.com/Puniru01/erdos-1045-note/blob/52b7221ac5943e292fd88cf5100aac5f829e3bb0/Note.tex#L90-L145) gives the odd-order and perimeter results credited in [issue 1363](https://github.com/1337isnot1337/solved-conjectures/issues/1363#issuecomment-7652548752). Its even corollary estimates the optimal product. We use the chord-layer entropy theorem for a strictly convex ordered polygon with all layer weights one and the coefficient $`23/1000`$ for $`n\ge420`$. The [finite proof of the entropy bound](https://github.com/Puniru01/erdos-1045-note/blob/52b7221ac5943e292fd88cf5100aac5f829e3bb0/REPRODUCE.md) is an external computer-assisted dependency. We did not rerun that verification. The starting Gram matrix comparison follows the [stability argument](https://github.com/Puniru01/erdos-1045-note/blob/52b7221ac5943e292fd88cf5100aac5f829e3bb0/Note.tex#L1156-L1225) in the same paper.

[Yuxuan Zhou’s paper](https://aixiv.online/pdf/2612.04400#page=1) gives the perimeter and chord-layer entropy inequalities. On [page 26](https://aixiv.online/pdf/2612.04400#page=26) Zhou describes the same results and certificates in the 12 December release.

[Yu’s Theorem 5](https://hexagonmath.org/pdf/2612.09875v2#page=7) also extends the structural result here. For every $`n\ge3`$ it gives exactly $`n`$ diameter pairs and strictly positive multipliers at every local maximum with nonzero product. The graph consists of one odd cycle with every other vertex attached directly to the cycle. Yu credits the graph argument and the two-motion test here.

## Bounded prior-resolution check

The [initial search](https://github.com/1337isnot1337/solved-conjectures/blob/fc4282ef65defa8639d5fdc5303986d8a2b98981/research/erdos-1045-even/sources.md) and [12 December claim](https://github.com/1337isnot1337/solved-conjectures/issues/1379#issuecomment-7652566975) record sources and search terms. The publication screen repeated the problem number, author names, arXiv identifier, fixed-diameter discriminant, distance product, diameter graph, tree, caterpillar, cycle and Fekete queries. We checked the [problem discussion](https://www.erdosproblems.com/forum/thread/1045) and [claims](https://www.erdosproblems.com/forum/thread/1045/proof-claims), arXiv, DataCite including Zenodo, figshare and ResearchGate, Hexagon, Palomar and relevant author and personal repositories.

The project checks covered both permanent branches, issue and PR histories, the Omega tracker including the development problem list, Principia Math statements and solutions, Lee Marshall's results and releases, Mathlib, formal-conjectures, AI proof trackers, the two graph-theory-AI lists, count-ex-machina and the open-problems catalogue. Some checks used indexes or repository filenames. The [formal-conjectures proposal](https://github.com/google-deepmind/formal-conjectures/pull/8425), [Open Math Agents bound](https://github.com/lefttosolve2/open-math-agents/pull/9568) and [authors' computation repository](https://github.com/StijnCambie/EP1045) do not supply the asserted uniform cycle and multiplier theorem. The same authors' questions on short paths and lemniscates concern different statements. The project has no other published row for this target.

We found no earlier result excluding both exceptional cases throughout this range. OpenAlex's record for the March source showed no citations, and the Semantic Scholar citation query returned an empty list. Other bibliographic requests timed out or were rate-limited. The search is bounded and the external results have not been independently refereed here.

## Mathematical checks

1. **Scope of the variation.** At a local optimum, a tree or a cycle with a zero multiplier allows deletion of at most one constraint. The active differentials are independent. In the active coordinates the omitted constraint may have zero velocity. Keeping it fixed in that case makes the second variation valid without any strict shortening assumption.
2. **Sign of the trace.** Forming the product of the two complex combinations gives the negative of the sum of two squares. The equilibrium term then cancels. The remaining scalar is the same quadratic form obtained by applying the signed Laplacian to squared radii. Its sign is nonpositive in the exceptional cases.
3. **Normalization.** In the two-motion argument diameter is one. Applying it to $`p_i/2`$ yields equation (1) of the Fourier proof by multiplying through by $`16/n^2`$ and dropping a nonnegative term. The strict test also precludes constant radii. The entropy estimate uses diameter two and counts both orientations, including exactly $`n`$ ordered pairs in the half-turn layer.
4. **Choice of origin.** The orthogonality of the translated squared radii is against regular directions in cyclic order. Actual angles enter only after the displacement bound. Using the centroid alone would leave an uncontrolled first harmonic. The graph supplies the inner radial bound even for a vertex on no cycle.
5. **Fourier comparison.** The polynomial has no negative Fourier coefficients. In the quadratic form its diagonal part is bounded below by the row estimate, and its subtracted Fourier terms need upper bounds. The high-mode estimate uses both signs of frequencies 2 through 5. Differences of these frequencies are at most 10, so there is no aliasing in the regular-mesh derivative norm.

## Reproducible finite checks

Run the two commands in the [verification instructions](README.md#verification) with assertions enabled.

- [check_trace.py](check_trace.py) constructs all 124 words of lengths two through six at two origins. It retains a stationarity residual for the unit-weight calculations and uses exact signed equilibrium stresses for the independent algebra check. These examples need not be optima. The tests give 173 coordinate exclusions and 248 positive circuit traces.
- [check_fourier.py](check_fourier.py) expands the scalar polynomial, reconstructs the Fourier coefficients and verifies the bounds using rational arithmetic, with $`22/7`$ as an upper bound for $`\pi`$. The final upper bound is $`526856873/545200000\lt0.97`$.

This is an author audit under the project's [temporary independent-review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). The checks cover finite identities and estimates. The general conclusion rests on the written proof and the cited external theorem. There is no Lean formalization of the new proof.
