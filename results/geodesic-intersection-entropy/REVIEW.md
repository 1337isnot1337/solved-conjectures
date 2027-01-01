# Written checks of the entropy result

OpenAI Codex and Cinna Davis

On 27 December 2026 UTC, separate OpenAI Codex sessions read the proofs. Each recorded the SHA-256 of the file it read. None reported a gap. The text was then read in full by Claude Opus 5.6, which prepared this publication and had no part in writing the proofs.

## Who read what

* **[Encoding pieces](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/PIECES.md).** Three readers (sessions 09, 15 and 23). They checked lifts that do not close up, the decoding after cuts, the choice of deck transformation at each join, the two candidate positions per crossing, the probability $`1/(4d^2)`$ for two different pieces, pairs within one piece, and the order of the limits in $`T`$ and $`d`$.
* **[Long windings](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/WINDING.md).** Two readers (sessions 15 and 23), assuming the counting lemma. They checked the running maximum of the projection under backtracking, the distance estimate when the cuff has distant endpoints, the counts of self-crossings and mutual crossings of cusp excursions, and the change of metric on the compact core.
* **[The lower rate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/LOWER.md).** Three readers (sessions 02, 09 and 23). They checked the normalization of the Liouville current, the monodromy and Euler characteristic of both covers, geodesics through a marked point, the identity for projected curves that are proper powers, and the bounds on length and multiplicity.
* **[The final statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/ENTROPY.md).** Two readers (sessions 09 and 23), who compared it with pages 4, 6 and 25–27 of the source and assumed the upper and lower bounds.
* **[Currents](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/CURRENTS.md).** Three readers (session 15 and two others), assuming the upper count. They checked the use of ergodicity for the flow rather than its time-one map, periodic orbits much shorter than the segment they shadow, and the hypotheses of the cited closing and entropy density theorems.

The Claude reading repeated these points. It also compared the constant with an independent value. A typical closed geodesic has self-intersection close to $`L^2/(2\pi^2q)`$. At that budget the upper bound $`\pi\sqrt{2q\epsilon}`$ equals exactly 1, the growth rate of all closed geodesics, so the coefficient cannot be lowered.

The proofs assume the published theorems cited in them, namely Huber's prime geodesic theorem, Lalley's concentration theorem, the continuity of the intersection form, and weak periodic closing with entropy density. All checks are internal. There is no numerical certificate. A partial [Lean formalization](FORMALIZATION.md) came later.

## From research to publication

The readers used the files in the [research package](https://github.com/1337isnot1337/solved-conjectures/tree/311150472a17e060b31d7a7c2568b3fd20f5926b/research/geodesic-intersection-entropy). In the published copies, links to companion files point to `main`. Two formulas were also retyped for GitHub: a line break in the definition of $`Q`$ in the counting lemma, and the name of the inverse hyperbolic tangent in the winding note. No mathematics changed.

| File | SHA-256 as read | SHA-256 as published | Links changed |
| --- | --- | --- | --- |
| [PIECES](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/PIECES.md) | `4c49b2b80a450bc15e413b3616c7ddeb9e88d6882dc1a38efb738a699888b7ce` | `3dfa1ef65e47dd447d1cdbfb295253194993640377aee32cc2630b07c9f42808` | 0 |
| [WINDING](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/WINDING.md) | `c59b49e78c684aa3672c78f2fd7bc337a2d8d279bda32561bb6fb70ecb19b9aa` | `d1fae3f18e27417db9ddc47e636f08dad692152c3382a10567fcdbfde948123a` | 1 |
| [LOWER](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/LOWER.md) | `b7e9beecbcc5dfc82d1bfbae2b6188293796cc6cfd1ac404e9f32a71c2b4f249` | `b7e9beecbcc5dfc82d1bfbae2b6188293796cc6cfd1ac404e9f32a71c2b4f249` | 0 |
| [ENTROPY](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/ENTROPY.md) | `08a4cc0acaf63f6a6150f7eb20f69b5a03e53f3cc7e36965f464f9f5d14a9efa` | `d2c27a47c4dc1d2144a661b6fda25a946bee83fd03fc630d2342302af611a69b` | 3 |
| [CURRENTS](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/CURRENTS.md) | `bc439bcd45ed789151140b395b785b3e95e149b92d76a09711a746e0621bedfe` | `e7b9105f81727f51a599e47d25d4b462991f9f55b627e068bfd7e29e8ecf6ac9` | 1 |
