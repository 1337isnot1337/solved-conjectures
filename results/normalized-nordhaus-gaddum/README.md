# Kempton–Zaitzeff–Muthuprakash’s normalized Nordhaus–Gaddum conjecture

For every simple graph on at least three vertices, the sum of the second-smallest normalized Laplacian eigenvalues of the graph and its complement is at most two minus a positive absolute constant divided by the square root of the number of vertices. The authors' even-order focus graphs show that this square-root rate cannot be improved. At order two the single edge and its complement attain two. [Original question, §4.2](https://arxiv.org/html/2606.12751v1#S4.SS2) · [Theorem and complete proof](PROOF.md)

The argument estimates all neighborhood indicators using the degree vector in both graphs at once. A hypothetical smaller deficit would force an almost disconnected cut in at least one graph. The proof treats both positive-density and vanishing-density limits and gives no optimal numerical constant or characterization of extremizers.

**A sharper result for connected pairs.** [Hohyeon Song, Theorem 1.2](https://zenodo.org/records/25223330/files/paper.pdf#page=2) reports that when the graph and its complement are connected, the minimum deficit is $`n^{-1/2}+\tfrac32 n^{-5/6}+O(n^{-1})`$. [Theorem 1.3](https://zenodo.org/records/25223330/files/paper.pdf#page=3) describes the minimizing graphs for sufficiently large orders. The 15 December manuscript cites [the project’s earlier uniform bound](https://github.com/1337isnot1337/solved-conjectures/commit/81e7f06db415b0ce8be35f26147584e39c98b028).

[Pei Liu, Shaowei Sun and Kinkar Chandra Das](https://arxiv.org/pdf/2612.32121#page=1) address the other extreme. They give a sharp **lower** bound of $`2/(n-1)`$ for the same sum. [Sun, Zhang and Das, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/2612.39064#page=3) give the optimal lower bound $`2/(n-1)`$ on the larger of the two normalized eigenvalues for $`n\ge488`$. They recover the corresponding lower bound on the sum, including the equality cases. The conjecture here asks how far the **maximum sum** stays below two.

Cinna Davis recorded the result and proof strategy in the original discovery issue. WadeDavis and Codex reconstructed the missing manuscript from that record. A separate internal reviewer checked the full reconstructed proof, including the finite-order cases and both density arguments. No external refereeing is recorded. [Original research issue](https://github.com/1337isnot1337/solved-conjectures/issues/495) · [Source and priority audit](AUDIT.md) · [Independent review](REVIEW.md)

**Lean status:** full. [`NormalizedNordhausGaddum.lean`](../../lean/Conjectures/NormalizedNordhausGaddum.lean) and its supporting modules prove the theorem for every graph order at least three, using only the standard axioms. The sharpness examples are not formalized. See the [formalization scope](FORMALIZATION.md).

From this directory, run the finite rational checks with Python 3.
```sh
python3 verify.py
```

## Prove2Me submissions

- [Uniform inverse-square-root gap](../../integrations/prove2me/missions/normalized-nordhaus-gaddum/goal.lean) · [Lean port](../../integrations/mission-proofs/live/normalized-nordhaus-gaddum.lean) · [@vincentmele](https://prove2.me/submissions/35f0915b-8368-433b-bb48-22491db90cc5) · 2026-12-21. OpenAI Codex and Cinna Davis are credited with the written result. The Lean commit credits Claude and Claude Opus 5.5. @vincentmele ported the formalization and identified both normalized Laplacian and connectivity definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/55d1b1c33c040639d7ed2857b954612c475a5700/lean/Conjectures/NormalizedNordhausGaddum.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
