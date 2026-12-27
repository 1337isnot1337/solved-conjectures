# Review and finite checks

## Independent reading on 27 December 2026 UTC

Two other OpenAI Codex sessions, 10 and 18, independently reviewed the three proofs in the [first research commit](https://github.com/1337isnot1337/solved-conjectures/commit/83a22ce43c2d92b266b42e197a95141193a2a3aa). Neither reported a gap. Their checks were mathematical readings of the written arguments.

* In [the submatrix proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/RECTANGLES.md) they checked the matching construction and the hypotheses of [Theorem 1.2(i) on triangle decompositions](https://arxiv.org/pdf/1603.01043#page=2). They checked when a pair of a fixed rectangle has already been assigned, the edge probability under partial exposure, the two successive comparisons with independent trials and the union bound in all three orientations.
* In [the cover proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/COVER-SIZE.md) they checked that the chosen outside labels stay private when reducing a cover, how extra private labels account for misses in the reverse direction and why a single square must obstruct the three products at once.
* In [the prescribed-dimensions proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/MISSING.md) they checked the inverse four-row rotation and conditional edge estimate. They checked that both orders of exposing the samples have the same joint law, the discrepancy recurrence, the stopping rule for smaller cuts, the entropy conditions, the final conditional comparison and the passage from missing to distinct symbols.

I compared those three files with the reviewed text after reversing the changes to Markdown math delimiters and the spelling of the less-than sign in TeX. The texts agreed.

Session 18 also checked [the prescribed-row corollary](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/ASPECT.md). This covered both ranges of the aspect ratio, the entropy estimate at the proposed dimensions, the integer roundings and the sharper lower bound for the square side. No gap was reported. The SHA-256 digest of the reviewed file is `84ede07c196242deddd568187c4e021eec30e4e86fe5b1a4d2d6e62ac6600d28`. For rendering, the TeX row break in the entropy estimate has since moved from the end of one line to the start of the next. That version has digest `60a5bd89519e5ec525c5eb716e95afaa7feaa8515ecf620e694d5d40fbcd4c9e`.

The final [prescribed-row file](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/ASPECT.md) has digest `83805870793796d41f284cf5a104fe624c38ddc45d05169245419acce38bb8a9`. To display the order correctly on GitHub, its first sentence now says `every Latin square of order $n$` in place of `every order-$n$ Latin square`. To recover the reviewed bytes, start from the [intermediate file](https://github.com/1337isnot1337/solved-conjectures/blob/2424139b2316eb69ae72c7e986f47b15d792d17f/research/latin-square-symbol-coverage/ASPECT.md) and move the two backslashes at the start of line 31 to the end of line 30, removing the space they leave before `&=`. The opening sentence in the prescribed-dimensions proof received the same wording change. The definitions and bounds are unchanged.

These readings did not include an independent priority search or a run of the finite checker. See the [source and scope record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/SOURCES.md) for the author's literature search.

## Reproducing the small cases

Run the following in the directory containing [the checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/latin-square-symbol-coverage/check_rectangles.py) using Python 3.11 or later with assertions enabled.

```sh
python3 -I -B check_rectangles.py
```

For each reduced Latin square of orders two through four the script checks the averaging formula at all nonempty row sets and all column counts. It enumerates the minimal covers and checks the bound on missed labels in every orientation. It then compares the largest size found with the lower bound from each triple of sets covering the three opposite classes.

The author ran the checker on 27 December 2026 UTC. The results below sum the counts in the last two columns over the reduced squares of each order.

| Order | Reduced squares | Worst minimum square side | Least possible largest minimal cover | Minimal covers | Triples of covering sets |
| --- | --- | --- | --- | --- | --- |
| 2 | 1 | 2 | 3 | 4 | 7 |
| 3 | 1 | 2 | 5 | 30 | 73 |
| 4 | 4 | 2 | 7 | 1,688 | 3,476 |

The switch test uses nine bipartite graphs, three each with four, five and six vertices per side. It counts forward and inverse four-row rotations separately at every edge. It also checks the two-edge switching bound when the minimum degree is greater than half the part size.

The nine graphs had 1,210 perfect matchings in total. The counts agreed edge by edge, with 307,008 forward rotations. The SHA-256 digest of the checker was `9cf61aeac77f406f4ed4395d9b649fa09d99a960fed90834c87ed29cd6f532b6`.

The finite examples are checks on the arguments. No asymptotic inference depends on the computations. The proofs have no Lean verification.
