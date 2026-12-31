# When two exchanges are necessary and sufficient

Fix a one-factorization on 34 points and keep one specified point as the root. A layout partitions the other 33 points into eleven triples. A colour wins if its edges connect all the blocks, including the singleton, after contracting the triples. A layout wins if every colour wins. An exchange swaps two points in different triples. Forget the order of the triples and the order of their entries.

**Theorem.** Suppose there is a winning layout $`W`$.

1. There are at least **100 distinct failing layouts** from which two exchanges on four different triples lead to $`W`$ in either order. Both intermediate layouts fail.
2. There are at least **100 distinct layouts at distance exactly two from the set of wins**. Each fails and has no winning single exchange. Two exchanges on four different triples win in either order, with the same final win in both orders.

In both conclusions the start has isolated triples in two different colours. The second conclusion allows the start and the final win to change. It rules out **every** winning single exchange, including exchanges to other wins.

Thus at these orders finding even one win and finding a start that needs exactly two exchanges are equivalent existence questions. For example, the [mixed circle](circle-switches.md), [fixed list](switch-prices.md) and [three-team](three-teams-33.md) results give the hypothesis. At order 33 take the usual completion by a root in the missing colours. See the [reduction](order-39/README.md#reduction-to-triples) and the [transfer to the graph](WildExchangeLift.lean).

This is a partial result toward [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), tracked as #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056). The hypothesis remains open for arbitrary factorizations. The argument uses the rooted triples of [Krystian Boruszewski's one-failure proof](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure), the [earlier two-exchange convention](two-exchange.md) and the idea of forcing a failure used in the [circle argument](circle-switches.md#two-exchanges-from-a-failing-centre).

A [bound on distinct starts](repair-density.md) holds for every factorization. If there are $`W`$ winning partitions at a fixed root, at least $`\lceil W/440\rceil`$ partitions at that root require exactly two exchanges. For instance, 29 regular colours give at least **117,840,332** such starts. The [Lean proof](WildDensityFinish.lean) also gives stronger bounds when fewer colours close the same four-set through the root.

## Forcing two failures

For each ordinary point $`p`$ of $`W`$, let $`c(p)`$ be the colour on the other two points of its triple. Write $`f(p)`$ for the mate of the root in this colour. It is in a different triple from $`p`$. Otherwise that triple together with the root would be closed in $`c(p)`$.

The **forcing exchange** at $`p`$ swaps $`p`$ with $`f(p)`$. It isolates the resulting triple together with the root in $`c(p)`$. If two forcing exchanges use four different triples, applying both produces a layout $`R`$ with both failures. The colours are different since their root mates are different. Each failure persists after reversing just the other exchange.

Two unordered pairs of such exchanges give different layouts. In a changed triple the two remaining points identify its former triple uniquely. This recovers the point sent out and the point received. We count the exchanges as unordered pairs of points, so a pair $`p,q`$ with $`f(p)=q`$ and $`f(q)=p`$ gives just one exchange.

## Counting the pairs

For any colour, its 17 edges must connect twelve blocks in $`W`$. At least eleven edges must go between blocks. Thus at most six edges are internal to triples. Since a destination point determines its colour by the edge to the root, each point has at most six preimages under $`f`$.

Let $`m`$ be the number of distinct forcing exchanges. Call an arrow $`p\to f(p)`$ one-way if $`f(f(p))\ne p`$. Write $`n`$ for the number of one-way arrows, $`k_i`$ for the number of them landing in triple $`i`$, and $`K=\max_i k_i`$. Then

```math
2m=33+n,\qquad \sum_i k_i=n,\qquad K\le18,\qquad 2K\le15+n.
```

For the last inequality, at a maximizing triple let $`a`$ of its three outgoing arrows be one-way. Then $`a\le n-K`$. The other $`3-a`$ have reversals, so $`K+3-a\le18`$.

Triple $`i`$ is involved in $`3+k_i`$ distinct exchanges. The initial upper bound on the number of **ordered** pairs of distinct exchanges sharing a triple is therefore

```math
\sum_i(3+k_i)(2+k_i)=66+5n+\sum_i k_i^2.
```

At a triple of maximum degree, distribute its $`3+K`$ exchanges by the other triple they touch. If $`r`$ use a particular other triple, the sum above counts $`r(r-1)`$ ordered pairs twice. Since $`r(r-1)\ge 2r-2`$ and there are ten other triples, we may subtract $`2\max(0,K-7)`$. Also $`\sum_i k_i^2\le Kn`$, and separating one maximizing triple bounds it by $`K^2+(n-K)^2`$.

The following complete integer check gives at least 200 ordered pairs on four different triples. Dividing by two proves the first assertion.

```python
for m in range(17, 34):
    n = 2*m - 33
    for k in range(min(18, n, (15+n)//2) + 1):
        collisions = 66 + 5*n + min(k*n, k*k + (n-k)**2)
        assert m*(m-1) - collisions + 2*max(0, k-7) >= 200
```

## Preventing shortcuts

Fix one of the layouts $`R`$ just constructed. Write $`A,B`$ for two triples isolated by the two exchanges, one per exchange. A single winning move would have to touch both, since leaving either triple in place preserves its failure. This gives at most nine candidates. If no single move wins, keep $`R`$.

Otherwise keep the four changed triples fixed and work in the **seven untouched triples**. Choose a point $`w`$ in one of the seven and let $`c`$ be the colour joining it to the root. On the other six triples there are eighteen points. Some two of them, say $`y,z`$, are matched to each other in colour $`c`$. Indeed a perfect matching on 34 points cannot match all eighteen to the other sixteen. Thus $`w,y,z`$ form a forbidden triple, with $`w`$ in a different triple of $`W`$ from either $`y`$ or $`z`$.

Choose a host triple $`H`$ among the seven, disjoint from $`w,y,z`$. There are at least four possible hosts, hence at least twelve positions for a first point $`p`$ of the host. Exclude $`f(w)`$ and the at most six preimages of $`w`$ under $`f`$. We can therefore arrange that exchanging $`p,w`$ is **not** a forcing exchange of $`W`$ in either direction.

Move $`w,y,z`$ into the host by three exchanges in that order. Each time exchange the incoming point with a different original point of $`H`$, starting with $`p`$. At the end we have three isolated triples in different colours. A single exchange cannot touch them all.

Stop at the **first** layout $`Q`$ in this sequence with no winning single exchange. The preceding layout has a winning exchange between $`A`$ and $`B`$. From $`Q`$ reverse the last auxiliary exchange and perform that winning exchange. They act on four different triples, so they commute. Both intermediate layouts fail because $`Q`$ has no winning single exchange.

## Why 100 different starts remain

Given $`W`$ and the unlabelled $`Q`$, join two old triples if some triple of $`Q`$ contains points of both. Look for components of size two where the change was a forcing exchange of $`W`$. The two original exchanges producing $`R`$ give two such components. There are no further ones.

* If we kept $`R`$, the seven other triples are unchanged.
* After one auxiliary exchange the extra component of size two comes from swapping $`p,w`$. We chose this exchange to avoid every forcing exchange. In two changed triples the received points determine the exchange, so no forcing exchange could give the same change.
* After two or three auxiliary exchanges every donor triple still contains at least one of its original points. It now also contains a point of $`H`$. The first two donors are different, so the host and all donors form a single component of size at least three. The remaining triples are unchanged.

This recovers $`R`$ from $`Q`$ and $`W`$. Different initial choices of $`R`$ therefore give different final starts, proving the second assertion.

## Lean verification

From [lean/](../../lean/) run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_repair_distance.sh
```

The [script](verify_repair_distance.sh) uses the earlier [factorization](WildFourDefs.lean) and [cut definitions](WildTwoExchanges.lean). It restates the two results, checks public theorem dependencies and replays the modules with `leanchecker`. No numerical input or result of an external enumeration is a hypothesis of either theorem.

* [Destinations](WildRepairLabels.lean), [incidences](WildRepairIncidence.lean) and [pair counting](WildRepairBounds.lean) give the 200 ordered pairs.
* [Simultaneous failures](WildRepairSquares.lean) and [recognition](WildRepairWitness.lean) express the two-triple changes using the equivalence relation of being in the same block.
* [Choosing the new triple](WildRepairSupply.lean) and [the distance proof](WildRepairDistance.lean) give `WildExchange.Double.one_hundred` and `WildExchange.Double.at_distance_two`. In the latter, `immediate` even allows an exchange inside a block. Both results take a winning layout as input.

Clear1nsight used OpenAI Codex for this argument and its formalization.
