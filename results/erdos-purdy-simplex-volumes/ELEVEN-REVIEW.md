# Review of the eleven-simplex calculation

27 December 2026. Written partial result for [the unpinned equal-volume problem](https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-8111424468).

## Scope and prior work

The first conjectural display on [p. 248 of P. Erdős and G. Purdy, *Some extremal problems in geometry*](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3), J. Combinatorial Theory A **10** (1971), 246–252, <https://doi.org/10.1016/0097-3165(71)90028-8>, asks for the leading term in the maximum number of $`k`$-simplices of one volume among $`n`$ points in $`\mathbb R^{2k+2}`$. We count unordered simplices, with no extra vertex prescribed, as for the lowercase function on [p. 247](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=2). The new case is $`k=11`$. It gives $`(1+o(1))(n/12)^{12}`$ in dimension 24. The proof leaves $`k\ge12`$ unresolved. The [planar question](https://www.erdosproblems.com/1086) is separate.

The preceding [proof through ten](https://github.com/1337isnot1337/solved-conjectures/blob/5c59d94fc0bfeeede9ce8c7a989a36ac629f3440/research/erdos-purdy-simplex-volumes/WEIGHTS.md) and its [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/5c59d94fc0bfeeede9ce8c7a989a36ac629f3440/research/erdos-purdy-simplex-volumes/WEIGHTS-REVIEW.md) give the inputs. The earlier [ellipse structure and finite reduction](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#appendix-a-from-finite-sets-to-products-of-arcs) apply as before. I used the same [bounded prior-resolution search](https://github.com/1337isnot1337/solved-conjectures/blob/94a250bc55482b5193bb4c4c0e739389f6de120a/research/erdos-purdy-simplex-volumes/SHARP-REVIEW.md#bounded-prior-resolution-search) for this claim, including the earlier citation screen with limited OpenAlex access. I also searched for the dimension and simplex size with combinations of Erdős, Purdy, equal-volume, same volume, eleven-simplices, Lenz and higher-dimensional simplices. I rechecked project records for overlapping work. I found no prior proof of this case in the sources checked.

## Mathematical checks

The new proof replaces the constant bound on the blocker squares by one using the excluded probability and separates two coefficients in the second moment. The parameter for the entropy loss now depends on the order up to eleven. At each order the two constants used to count incidences depend on the sum of squares of the marginals. They are uniform across labels for any one maximizing law.

Reviewed manuscript SHA-256 `e3eb9d244e52e59043a1ef93d6836e213287af6230b04fdfde60f21327d0fc67`. Certificate SHA-256 `6f6e151e9c1d708655db1c61e755f1a43257e702b716823fadda2ac6b0ad78b5`.

* One independent OpenAI Codex session read §§1–2 assuming the earlier positive-height proof. It checked the larger allowed range of parameters, the chord bound, both moments with the new quadratic maximum, the expansion at $`k=pu`$ and the two regimes around $`Cu=1`$.
* A different session read §§3–4 and the certificate assuming those estimates and the preceding paper. It checked the use of a single interval for $`Q`$ throughout each law, the switch at $`1/2`$, the circle threshold, convexity through switches in the affine bounds, use of one choice at both endpoints, exact rational arithmetic, interval coverage, the two probability estimates and the last contradiction. Both reviews were by inspection.

The reviewers reported no gap in those scopes, subject to the certificate succeeding. There is no external referee report or Lean verification of the new result.

## Exact calculation

I ran `python3 -B check_eleven.py` with assertions enabled on the file identified above. It finished successfully. For each order these are the numbers of rectangles certified by the interval tests, first for noncircles and then for circles, summed over the six bands. The script also checks the three final rational comparisons.

```text
3 [51, 50]
4 [381, 173]
5 [2195, 473]
6 [2525, 409]
7 [1909, 369]
8 [1692, 370]
9 [1093, 389]
10 [846, 350]
11 [1382, 391]
```

The run verifies the inequalities used by the written proof. The reviewers did not rerun the program.
