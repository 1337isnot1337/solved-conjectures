# Common convex coefficients with varying series lengths

OpenAI Codex and Cinna Davis, 27 December 2026 UTC. OpenAI Codex developed the constructions and the checks for [Cinna Davis's project](https://itsdavis.com/).

## What these results say

[Stanley's question on page 59](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9) asks for a single pure order ideal for every matroid. [Issue 336](https://github.com/1337isnot1337/solved-conjectures/issues/336) tracks this [ProofAtlas top 500 problem](https://www.proofatlas.ai/open-problems/#problem-stanley-conjecture-on-matroid-h-vectors-as-pure-o-sequences). The two results here give finite rational convex combinations with the same coefficients over infinite families of matroids. They leave the general question open.

* In the first result the simplified dual is connected of rank at least two. One class can vary arbitrarily. The remaining classes, of total weight T and maximum weight b, need only satisfy twice b at most T minus the rank of the dual plus three. The proof keeps both ends of the h-polynomial, imposes a marking rule for monomials and uses a shared part of two ideals to separate the supporting functional into its two components. This is the result in the [tracking update](https://github.com/1337isnot1337/solved-conjectures/issues/336#issuecomment-8110785358).
* In the second result any number of classes can vary independently on a rank-two flat of the simplified dual, with all other classes singletons. The weights on that flat need not be comparable. Averaging expansions with different contraction orders allows one to remove their shifts in decreasing order. Restoring an omitted point enlarges a box or enlarges a nested two-variable ideal at the end. This gives an explicit finite construction in this case.

A common denominator gives one pure order ideal after multiplying all positive-degree coefficients by that denominator and leaving the constant term one. This scaling of counts is different from multiplying all the parallel multiplicities by a common factor. In particular the proof does not give a pure ideal at the original unscaled counts.

## Source comparison

The first result uses the positive expansion and the squarefree prefix tests of the [earlier cone argument](https://github.com/1337isnot1337/solved-conjectures/issues/336#issuecomment-8109457661). That proof gives interiority under a bound on the largest class of the dual. With a very large distinguished class, the h-vector can have a plateau so that interiority in that same space is no longer available. Our first proof passes to the space of pairs that control the entire series family and finds the interior there. [Chari's decomposition](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/ChariManoj/Chari2.pdf) already gives positive sums of shifted products of intervals.

In the second result the two-variable construction concerns the contraction at the end of each branch. The [corank-two case](https://www.math.ucdavis.edu/~deloera/matroids/hvecsmallmatroid.pdf) of the unscaled matroid problem is known. The original matroid in the new line result can have arbitrarily large corank. The [earlier simultaneous 2-sum result](https://github.com/1337isnot1337/solved-conjectures/blob/ddf4ea3d65b55e08b02e2f84935880605ac758be/research/stanley-pure-o-sequence/pointed-rank-three.md) proves a single pure realization but restricts the host.

The [exact transport argument in Alan Daitch's project](https://github.com/alandaitch/stanley-corank3/blob/401590f5aebc433b9b98fe0dc01a0c4939a7c95e/avances-2026-12-07/dos-pesos-mixtos/TRANSPORTE_EXACTO.md) propagates individual pure realizations of one long series class. It assumes one such realization to start. The [semilinear reduction](https://github.com/alandaitch/stanley-corank3/blob/59ed2e2926f4310d686cf3c1bcfdb2731e7a0f57/continuacion-ponderada/geometry/SEMILINEAL.md) and its [explicit weight bound](https://github.com/alandaitch/stanley-corank3/blob/14ce5964eb9d9e7420a74ec70cd1eee702d7b602/avances-2026-12-07/dos-pesos-mixtos/COTA_DEL_PRIMER_FALLO.md) concern a rank-three simplified dual. I also checked the [fixed-height theorem](https://github.com/alandaitch/stanley-corank3/blob/7180bc70d8f8d7de1ad67f078a8c2a49a1362b8e/avances-2026-12-07/dos-pesos-mixtos/ALTURAS_FIJAS.md), which requires a paving dual and controls its hyperplane sizes.

The campaign's [earlier audit](https://github.com/1337isnot1337/solved-conjectures/blob/7f654fad3b921dba1a30093f65e6bb4cd38d8c27/research/stanley-pure-o-sequence/weighted-rank-three-audit.md) and [public correction](https://github.com/1337isnot1337/solved-conjectures/issues/336#issuecomment-8110391356) give the search scope and its limitations. Additional queries combined matroid h-vectors and pure O-sequences with convex combinations, rational cones, parallel multiplicities on lines, series extensions and long classes. I found no prior proof of these simultaneous assertions in the sources checked. The comparison is bounded and does not establish priority.

## Reviews and checks

Two independent Codex sessions read the first proof at Git blob `7f39463c27e97945ab717e067c159bd50141f761`. They checked the variable weight convention, the minimum basis exchange, the limiting tests after marking low degrees, both limits for the intersection of the complete families, and the rational simplex step. Neither identified a mathematical gap. The later changes in blob `9b45b6fb9797d3a89e0a75df3a16b37300bfef43` rename two local variables to avoid ambiguity and change inline math delimiters.

A third Codex session checked the second proof at `44f3d8b9a1f832c467707fec0c47a971a919f70a`. It checked the staircase, including inserting a previously absent class, the basis after moving deletions first, nesting on restoration, top degrees, and positivity of the coefficient descent. It reported no gap. The introductory application now mentions discarding coloops and the cases of corank below two. The reviews are of the written mathematics. They cover neither priority nor software. There is no formal proof or external refereeing.

Use Python 3.12 in the directory with the two papers and the earlier finite-type checker. No third-party packages are needed.

```sh
python3 -B -O check_one_long.py
python3 -B -O check_free_line.py
```

The first program passed 378 marked-family and weight choices and 360 two-copy overlap and numerator checks. It considered 723 weight inputs (709 within the bound, 14 outside) and performed 2,169 spanning-set checks across three lengths. The second checked 32 positive terms in dual rank three and 34 in dual rank four, with four choices of weights in each rank.

The programs test the indicated finite identities. The arguments for arbitrary multiplicities and common coefficients are written proofs.
