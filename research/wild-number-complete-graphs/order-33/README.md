# Winning partitions at orders 33 and 34 with few distinct forbidden triples

**Theorem.** Fix a one-factorization of $`K_{34}`$ and a root $`z`$. For each colour, record its root mate together with the two ends of each of its 16 other edges. If there are at most **310 distinct triples** among these 528 records, the wild number is **22** both before and after deleting the root. At least **75,124,955,464,023** partitions of the ordinary points into eleven triples win. At least **170,738,535,146** partitions require exactly two exchanges to win.

These counts hold for any prescribed root satisfying the 310-triple bound. An [example at the endpoint](dense-pairs.md#an-example-at-310) gives two partitions for which all 495 single exchanges fail. Every Steiner triple-system colouring meets the bound, even after redrawing up to eight colour classes.

A separate argument gives the same wild number for [certain redraws on nine or ten classes](steiner-redraws.md), with the guaranteed counts shown separately in the table below. The ten-colour example has 336 distinct triples. A different sufficient condition at order 34, with the root chosen after seeing the colouring, is at least **2,610 alternating squares**. Both unrestricted cases of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) remain open.

This is a computer-assisted proof. The [audit](audit.md) separates the written arguments, the exact numerical certificate and the Lean theorems. In particular, the [transfer at 310](../WildNearApply.lean) takes the two numerical estimates below as explicit hypotheses.

## Wins and two exchanges

Keep $`z`$ as a singleton and join each triple by two edges. The partition wins if every matching connects the twelve contracted blocks. Equivalently, no nonempty proper union of ordinary triples is closed for a colour. An ordinary vertex set is closed when, after adjoining $`z`$ just for odd cardinality, it is matched internally in that colour. For a union of blocks and its complement these tests agree. A recorded triple is therefore forbidden as a block in a win.

In a minimum proper colouring at order 33, adjoin a new vertex and use the unique missing colour at each point on its new edge. This gives a one-factorization. Every matching has one edge to the singleton so removing it preserves connectivity among the ordinary blocks. Thus the same partitions and ordinary exchanges apply to both orders. The [component bound](../order-39/README.md#reduction-to-triples) gives 22 as a lower bound. The [graph proof](../WildExchangeSharp.lean) checks the two sharp values from a win.

Let $`p`$ be the uniform winning probability. The [number of partitions](../WildSupportCount.lean), without block or point ordering, is

```math
 N=\frac{33!}{(3!)^{11}11!}=599606337852121600000 .
```

Count starts with two triples closed with the root in different colours, no winning single exchange and two exchanges on four distinct triples which win in either order. The [comparison from #3961](../repair-density.md) gives at least $`\lceil Np/440\rceil`$ distinct such starts. All counts below use only these starts.

## Two bounds for the winning fraction

Write $`g(A)`$ for the number of colours recording the triple $`A`$, $`n_i`$ for the number of triples of multiplicity $`i=1,2,3`$ and $`m=n_1+n_2+n_3`$. A colour can record a triple only by matching one of its points to the root. Each ordinary point occurs in 48 records, sixteen in its own root colour and one in each of the other 32. Each pair occurs in three, once as an edge and once with each endpoint as root mate. Consequently $`176\le m\le528`$. Equality at 176 means all multiplicities are three on the support, or equivalently each ordinary pair is in exactly one supported triple. This is the [Steiner case](../WildSupportSteiner.lean).

For each of the 528 unordered pairs of colours count the alternating four-cycles in their union. Let $`S`$ be the sum and $`T`$ the number of pairs giving seven squares apiece. Each pair gives at most seven since the cycle lengths are even, at least four and sum to 34. Let $`R`$ count squares through the root. Two colours record a common triple exactly when its union with the root is their square there. Thus

```math
 n_1+2n_2+3n_3=528,\quad R=n_2+3n_3,\quad 2R+n_2=3(528-m).
```

The [frame proof](frames.md) and [exact check](verify_33.py) give

```math
\begin{aligned}
 m-0.045n_2+0.0316T+137281p&\ge321.33,
\\ m-0.045n_2+0.0165S+137281p&\ge365.55 .
\end{aligned}
```

The new ingredients in the frame calculation are [degree moments by multiplicity](frames.md#degree-moments-using-multiplicities) and a [joint count of subdivisions](bands.md) that keeps the same nine-point family when passing between hub sizes. The [hexagon analysis](tight-pairs.md) and [counts in tight neighbourhoods](dense-pairs.md) give $`T\le358`$ and $`S\le3526`$. Thus $`m-0.045n_2\lt310.0172`$ suffices without counting cycles in the given factorization.

For a prescribed root, at most 272 tight pairs have the root on their hexagon. The [rooted hexagon bound](root-hexagons.md) gives $`2T+3m+n_2\le2128`$ and $`2S+3m+n_2\le8464`$ independently of the frame estimates.

## Quantitative consequences

The margin in the table is 10,000 times a guaranteed lower bound on $`137281p`$. Multiply it by $`N`$, divide by 1,372,810,000 and round up for the wins. Divide by 440 and round up for the starts. The last row alone chooses the root. In the redraw rows the hypotheses concern the initial Steiner system and the specified colours.

| Condition | Margin | Distinct wins | Distinct starts |
| --- | ---: | ---: | ---: |
| $`m\le310`$ | 172 | 75,124,955,464,023 | 170,738,535,146 |
| $`m\le309`$ | 10,172 | 4,442,854,924,302,548 | 10,097,397,555,234 |
| $`m=176`$ | 1,338,592 | 584,660,839,444,749,934 | 1,328,774,635,101,705 |
| At most eight redrawn colours | 90,992 | 39,742,848,532,455,510 | 90,324,655,755,581 |
| [Nine colours under the incidence bound](steiner-redraws.md#substitution) | 160 | 69,883,679,501,417 | 158,826,544,322 |
| [Ten colours under the incidence bound](steiner-redraws.md#substitution) | 135 | 58,964,354,579,321 | 134,009,896,772 |
| Ten colours, no Pasches | 73,230 | 31,984,886,561,804,522 | 72,692,924,004,102 |
| $`S\ge2610`$, free root | 2,210 | 965,268,323,113,315 | 2,193,791,643,440 |

* Even using only $`T\le528`$ proves a positive margin of 6,452 for $`m\le304`$. Substituting 358 in the first inequality gives the first two rows. For the Steiner and eight-colour rows we retain the earlier counts [checked with 363](../WildSupportApply.lean).
* If $`r\le8`$ colours are redrawn, $`m\le176+16r\le304`$. Also $`m\le176+n_2+r(r-1)\le232+n_2`$. For the latter, [count old triples by the number of changed colours](../WildSupportSteiner.lean). Alternatively [name the new colours by their root mates](steiner-redraws.md) and eliminate $`\lambda`$ from the two bounds there. Hence $`m-0.045n_2\le304-0.045\cdot72`$. For nine and ten colours use the second estimate and the square bounds in that proof.
* When choosing the root, the sum of $`R`$ over the 34 choices is $`4S`$. Take a root with $`17R\ge2S`$. If $`S\ge2610`$ then $`R\ge308`$, hence $`m\le322`$. At $`m=322`$ we have $`4S\le51(528-m)`$, so $`S\le2626`$. For $`m\le321`$ the same linear bound gives $`m+0.0165S\le321+0.0165\cdot51\cdot207/4`$, which is smaller than $`322+0.0165\cdot2626`$. This proves the last row.
