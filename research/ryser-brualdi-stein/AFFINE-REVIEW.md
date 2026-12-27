# Verification of the affine block partition theorems

[Issue 2443](https://github.com/1337isnot1337/solved-conjectures/issues/2443) asks for an all-orders near-transversal. These results concern block extensions and are partial. They give a partition into full transversals over a suitable plex, or an orthogonal mate of the entire extension under the hypotheses of Theorem 1.

## Written review

OpenAI Codex developed the argument in session 24 on 27 December 2026. A separate Codex session, session 18, reviewed [the proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/AFFINE-MATES.md) in the version at SHA-256 `d61c407e137d0a045030f6add40318eec77118c0e4ebfbf253abc5cd7f7e8ecf` and reported no proof defect at 01:18 UTC that day. The only later change to that text was to wrap one inline formula in code delimiters for GitHub rendering.

The review covered the color and packet degrees, preservation of multiplicities, the two injectivity conditions, extension at the last hyperplane and the special case in characteristic two. It also covered the affine matching sizes, the Hall bound, signed weights, nonnegativity and the dimension estimates in both stated theorems. It excluded the code, priority and the unrestricted conjecture. There is no Lean verification of these results.

## Finite checks

The author ran [the checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/check_mates.py) with Python 3 and assertions enabled on 27 December 2026. It uses the standard library and seed 2443.

* For cyclic bases of orders two through 27, every integer $k$ with $`8n\le k\lt10n`$ and $`\gcd(2,n)\mid k`$ passed the nonnegativity, line sum and aggregate checks.
* A nonuniform example of order three with $k=8$ passed the packet splitting and distinct labeled triple checks.
* The checker formed 30 explicit partitions using independent invertible maps and translations in dimension three. It used six trials per pair $`(p,n)`$ in $`\{(2,2),(2,3),(2,6),(3,3),(3,5)\}`$. In each it checked every full transversal, disjointness and coverage of the blocks above the chosen $p$-plex. These examples use three independent dual coordinates, so they test a special case of the local linear step.

## Related results

[Pula, Theorem 3](https://arxiv.org/pdf/1008.0176#page=4) supplies the signed 2-weight. The detachment argument is a special case of the method of [Bahmanian, Theorem 3.1](https://arxiv.org/abs/1710.03847). The proof includes both steps. [Earlier research](https://github.com/1337isnot1337/solved-conjectures/tree/e25188387aac103f3e3849fb528ff7205e7b08a0/research/ryser-brualdi-stein) treats transfer through a connected 2-plex and related constructions.

In addition to the [target screen](https://github.com/1337isnot1337/solved-conjectures/issues/2443#issuecomment-8107803159), searches covered orthogonal mates of Latin square products and extensions, plexes and integer weights, amalgamations, detachment and finite vector space blocks. I did not locate these partition statements with independently varying affine maps. This is a bounded search.
