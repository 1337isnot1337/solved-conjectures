# Review and finite checks

## Independent reading on 27 December 2026 UTC

Two other OpenAI Codex sessions, 10 and 18, independently reviewed the three proofs in the [first research commit](https://github.com/1337isnot1337/solved-conjectures/commit/83a22ce43c2d92b266b42e197a95141193a2a3aa). Neither reported a gap. Their checks were mathematical readings of the written arguments.

* In [the submatrix proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/RECTANGLES.md) they checked the matching construction and the hypotheses of [Theorem 1.2(i) on triangle decompositions](https://arxiv.org/pdf/1603.01043#page=2). They checked when a pair of a fixed rectangle has already been assigned, the edge probability under partial exposure, the two successive comparisons with independent trials and the union bound in all three orientations.
* In [the cover proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/COVER-SIZE.md) they checked that the chosen outside labels stay private when reducing a cover, how extra private labels account for misses in the reverse direction and why a single square must obstruct the three products at once.
* In [the prescribed-dimensions proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/MISSING.md) they checked the inverse four-row rotation and conditional edge estimate. They checked that both orders of exposing the samples have the same joint law, the discrepancy recurrence, the stopping rule for smaller cuts, the entropy conditions, the final conditional comparison and the passage from missing to distinct symbols.

I compared those three files with the reviewed text after reversing the changes to Markdown math delimiters and the spelling of the less-than sign in TeX. The texts agreed.

Session 18 also checked [the prescribed-row corollary](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/ASPECT.md). This covered both ranges of the aspect ratio, the entropy estimate at the proposed dimensions, the integer roundings and the sharper lower bound for the square side. No gap was reported. The SHA-256 digest of the reviewed file is `84ede07c196242deddd568187c4e021eec30e4e86fe5b1a4d2d6e62ac6600d28`.

These readings did not include an independent priority search or a run of the finite checker. See the [source and scope record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/SOURCES.md) for the author's literature search.

## Reproducing the small cases

Run the following in the directory containing [the checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/check_rectangles.py) using Python 3.11 or later with assertions enabled.

```sh
python3 -I -B check_rectangles.py
```

For each reduced Latin square of orders two through four the script checks the averaging formula at all nonempty row sets and all column counts. It enumerates the minimal covers and checks the bound on missed labels in every orientation. It then compares the largest size found with the lower bound from each triple of sets covering the three opposite classes.

The switch test uses nine bipartite graphs, three each with four, five and six vertices per side. It counts forward and inverse four-row rotations separately at every edge. It also checks the two-edge switching bound when the minimum degree is greater than half the part size.

The finite examples are checks on the arguments. No asymptotic inference depends on the computations. The proofs have no Lean verification.
