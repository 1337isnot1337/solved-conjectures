# Logarithmic bank footprints and zero BEC piece slack

**Scope:** Exact-product packing for an attached-island host class and arbitrary capped source. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Statement

Use the [random-bank zero-slack model](bec-random-bank-zero-slack.md), but allow edges between later pieces in a specified order. There are q pairwise anticomplete banks of size at most b+1 and p later pieces of full size b+1. Shapes inside banks and pieces are unrestricted. Between any bank and any later piece the edges are a matching of size at most b+1−s, with 1≤s≤b and s/log n tending to infinity. In a later piece, at most s/32 vertices may have a neighbor in an earlier *later* piece.

Count all incoming target edges into later piece i, including both banks and earlier later pieces, and assume at most λᵢb, λᵢ≥1, with reverse degree at most b/64 at each column. Set Hᵢ=ceil(8λᵢ), Jᵢ=ceil(32λᵢ). As before assume q+p+sum Jᵢ≤a/4, max λᵢ=o(b), and now require Hᵢ≤s/32. Then the whole exceptional set prepackages legally for arbitrary capped source with a≤b and (a+1)(b+1)≤n+1. No clean columns or spare slots are needed; even the number of positions missed by one bank may be only polylogarithmic.

## One-bank dominance gives a short exposure instead of a square-root loss

Use the independent uniform bank permutations, padded to b+1 slots, of the earlier theorem. Fix x outside the bank classes and a later piece V. Let pⱼ be the fraction of bank j's full class adjacent in H to x, so sum pⱼ≤1. For pⱼ≤1/2 at every bank, the existing expected-legal argument gives at least exp(−2)(b+1) expected legal columns. Exposing at most b marked positions with martingale increments at most 2 as before, Azuma's bound gives at least b/16 legal columns except with probability exp(−c b) for an absolute c>0.

Otherwise fix a dominant bank with pⱼ>1/2. Let U be the target columns that this bank does not meet. Its size u is at least s. For each other bank, let Xⱼ count its marked slots that are matched into U. Its queried slots form a fixed subset of size at most u; it samples a uniform marked subset of the b+1 slots. For any t>0 the expansion of its exponential moment over query subsets gives
~~~math
 \mathbb E\exp(tX_j)\le
 \exp\bigl((\exp(t)-1)p_j u\bigr).
~~~
In detail, the probability that a specified k-subset of slots is entirely marked is at most the k-th power of pⱼ, by sampling without replacement, and the expansion has nonnegative coefficients. The Xⱼ are independent across banks, and their sum has total first-moment proxy u/2 since sum of nondominant p-values is at most 1/2. Taking t=log(3/2) bounds the probability of at least 3u/4 marked hits by
~~~math
 \exp\left(u/4-(3u/4)\log(3/2)\right)\le \exp(-u/20).
~~~
Each marked hit can forbid at most one column. Even allowing repeated hits, this implies at least u/4 legal columns in U except with that failure probability. There are no hits from the dominant bank itself in U.

In either case there are at least s/16 bank-legal columns for x,V outside an event of probability exp(−c' s) for some absolute c'>0. A union bound over the at most n p pairs fixes a single bank history that works for all. This replaces the previous δ²b concentration condition with s≫log n, because the dominant case only counts hits into its small missed footprint.

## Keep hard rows legal under the later history

Regardless of what the previously placed later pieces do, their placements can remove legal columns only among the at most s/32 directly touched columns. At least s/32 allowed columns consequently remain for every unused nonbank row at every stage. Choose the unused class with at most Hᵢ hard rows and at most 4λᵢb forbidden entries as in [the clean-column repair](bec-clean-columns-zero-slack.md); the total-board bound now includes the direct edges. Each hard row still has at least Hᵢ legal columns and can be greedily assigned a distinct one. The remaining bad columns use at most Jᵢ helpers; protect the assigned hard rows and use the same one-neighbor helper condition and Hall completion. Eligibility uses the cap on total earlier neighbors at a target column, so allowing direct links does not change the counting once this cap is respected. This proves legal prepacking, and the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md) gives full packing under its existing core and interface assumptions.

## Exact witness with near-spanning bank matches and direct links

Let a=b be even, n=b²+2b, r=floor(log b), s=floor((log b)²), and q=p=r. Take each bank as a clique of size b+1−r and select an active subset of b+1−s vertices. Each later piece has order b+1; its internal graph is K_(b+1) minus a 4r-regular circulant. For every bank and every later piece, map the bank's active subset by a matching into a footprint missing exactly s columns. The missed sets for odd and even banks are disjoint, so every column receives a bank edge. In every later piece choose one designated vertex belonging to all bank footprints, and join all designated vertices in a complete graph across the later pieces. This adds direct links between every pair but affects at most one column of each piece.

Every contacted bank vertex has degree b−r+r=b. Every later column has at most 2r−1 incoming neighbors; the total earlier incidence is at most (r+1)b for all large b. Set λᵢ=r+1; the helper budget is O(r²)=o(b) and Hᵢ≤s/32 for sufficiently large b. The all-pairs footprint deficit is polylogarithmic and fails the preceding square-root-scale concentration condition.

Attach every later vertex to h=2r+1 core vertices by shifted injections, and attach none of the banks. A designated vertex attains degree (b−4r)+r+(r−1)+h=b; all other caps hold. The usual regular core circulant of degree the largest even integer at most b−h has high degree, sparse neighborhoods and centered norm O(sqrt(b log n)); h=o(b) and the exceptional order O(b log b) give the same normalized upper-cut error o(log⁻² n). With an a-regular source the actual product is n+1. Thus the witness has full later pieces and no clean columns, and packs against every capped source.

## Audit

Checked the hypergeometric moment bound as an expansion over fixed query slots, which does not treat marking events within one bank as independent. The random bank history is chosen uniformly once; the later touched-set bound is deterministic and valid for any ensuing repair history. Neither very small (bounded) bank deficits nor dense direct links spread across most columns are covered. No independent review or priority claim is made.
