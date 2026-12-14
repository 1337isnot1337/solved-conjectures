# Matchable holes in a maximum digon barrier

**Status:** completed conditional packing reduction for Bermond–Thomassen. Direct written self-audit; no independent review, formalization, priority claim, or full resolution.

Let $`D`$ have minimum out-degree at least $`2k-1`$ and let $`J`$ be the undirected graph of its digons. If $`J`$ has fewer than $`k`$ matching edges in a maximum matching, choose a **maximum Tutte–Berge barrier** $`S`$: it maximizes the number of odd components of $`J-S`$ minus $`|S|`$. Put $`U=V(D)\setminus S`$ and let $`Q`$ be the graph of missing pairs in $`D[U]`$, where a pair is missing if neither direction occurs.

**Theorem.** If $`Q`$ has a vertex cover $`C\subseteq U`$ that can be matched by digons into $`S`$, then $`D`$ contains $`k`$ disjoint directed cycles. In particular a counterexample has a missing pair outside every maximum barrier. More generally, it cannot have a cover of its missing pairs whose vertices satisfy Hall's condition into the barrier through mutual arcs.

## Matching the barrier and prescribed holes simultaneously

Write $`m=\nu(J)`$. By the [Tutte–Berge formula](https://homepages.cwi.nl/~lex/files/tutteb.pdf), the barrier has $`n-2m+|S|`$ odd components outside it. Since there are only $`n-|S|`$ outside vertices, $`|S|\le m<k`$.

There is a matching of $`S`$ into $`U`$ using only edges of $`J`$. Otherwise [Hall](https://doi.org/10.1112/jlms/s1-10.37.26) gives $`X\subseteq S`$ with fewer than $`|X|`$ neighbors in $`U`$. Restore $`X`$, taking the new deletion set $`S\setminus X`$. At most $`|N_J(X)\cap U|`$ original components can be touched, and all untouched odd components stay odd. The odd-component count therefore drops by less than $`|X|`$ while the deletion set loses exactly $`|X|`$ vertices, contradicting maximality of the original barrier. In fact the same argument can match $`S`$ into distinct odd components when adjacency means having a mutual edge to a component, but the vertex version suffices.

Now in the bipartite mutual graph on $`S,U`$ take a matching saturating $`S`$ and another saturating $`C`$. Among the matchings saturating $`S`$ choose one covering as many vertices of $`C`$ as possible. If a vertex of $`C`$ is missed, its alternating path in the symmetric difference starts with an edge of the matching saturating $`C`$. Every step into $`S`$ permits a step back along the matching saturating $`S`$. Its other endpoint therefore lies in $`U`$, is covered by the current matching but not by the matching saturating $`C`$, and is not in $`C`$. (A start vertex of degree one in the symmetric difference cannot lie on an alternating cycle.) Swapping the path preserves saturation of $`S`$ and improves coverage of $`C`$, a contradiction. Thus we can select $`|S|`$ digons simultaneously covering the barrier and the missing-pair cover.

## Finish by semicomplete packing

Delete those selected digons. The remainder is semicomplete: no missing pair of $`D[U]`$ survives deletion of $`C`$. Its minimum out-degree is at least $`2(k-|S|)-1`$, and it is nonempty because $`|S|<k`$ and the degree floor forces sufficient original order. For a semicomplete digraph at that degree the exact packing bound follows from the [tournament theorem](https://perso.ens-lyon.fr/stephan.thomasse/liste/BTtournament.pdf#page=1): either it is a tournament or remove a digon and use induction, since deleting two vertices drops minimum out-degree by at most two and semicompleteness is hereditary. Apply this to the remainder for $`k-|S|`$ cycles, then adjoin the reserved digons.

If a particular cover $`C`$ is supplied, checking its matchability is polynomial. Selecting such a cover is a different problem and is not claimed efficient. No degree bound on $`Q`$ alone forces this criterion, and it is not claimed that every barrier of every first counterexample admits a matchable cover.

## Quantitative consequence in the two-degree shell

Use the [two-degree shell](TWO-DEGREE-DIGON-SHELL.md), with $`n=3k+j`$, minimum total degree $`4k-2`$, maximum barrier size $`k-1-t`$, and $`0\le t\le j\le k-2`$. Every retained vertex has at least $`k-1-j`$ mutual neighbors in all of $`D`$, and at most $`2t`$ mutual neighbors in $`U`$. It therefore has at least $`k-1-j-2t`$ mutual neighbors in $`S`$. If $`Q`$ has a cover of size at most $`k-1-j-2t`$ the cover is matchable into $`S`$ by greedy matching, and the theorem applies. In particular a maximal matching of missing pairs supplies a cover of size at most twice the maximum missing-pair matching number. If the cover lies entirely among the singleton components of $`J-S`$, the larger allowance $`k-1-j`$ suffices because those vertices have no mutual neighbors in $`U`$.

## A local-degree test without a barrier

There is also a simpler criterion when the missing-pair graph of the whole digraph has a known small cover $`C`$, with $`b=|C|\lt k`$. If each $`c\in C`$ has at least $`b`$ mutual neighbors in the original digraph, then a digon matching saturates $`C`$. To see this, take a matching maximizing the number of covered vertices of $`C`$. If $`c`$ is uncovered, no mutual neighbor can also be uncovered, or one could add the edge. Nor can a neighbor be matched to a vertex outside $`C`$, since swapping that edge for the one to $`c`$ would improve coverage. Thus each mutual neighbor is matched to a distinct vertex of $`C\setminus\{c\}`$, which is impossible with at least $`b`$ neighbors. Discard any matching edges not touching $`C`$. At most $`b`$ reserved digons remain; their deletion leaves a semicomplete graph at the corresponding degree threshold, so the tournament reduction finishes.

It suffices here to impose total degree $`d^+(c)+d^-(c)\ge n+b-1`$ only at vertices of the cover. This uses $`d_J(c)\ge d^+(c)+d^-(c)-(n-1)`$. Unlike the barrier theorem, it does not require a maximum-barrier computation or that the entire digraph obey a total-degree floor. The case $`b=0`$ is simply the semicomplete consequence.

Classical ingredients are Tutte–Berge, Hall, and the tournament case. The semicomplete case alone is their standard quick consequence of deleting a digon. The structural point here is that a matched missing-pair cover can be deleted at no additional vertex cost when removing the barrier. Direct audit checked the choice of a **maximum** barrier, disconnected components touched by restoration, and the endpoints of the alternating path. No priority is asserted.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/134870083bd9112e207283fe0646062786b14852/research/bermond-thomassen-barrier-matched-deletion.md), blob `a27cadde28e91a513b06255132a899c8d3841de0`.
