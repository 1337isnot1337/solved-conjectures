# Crossing a single failed cut

This is a written partial result on [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). Fix a one-factorization on $`n+1`$ points with a prescribed root and partition the ordinary points into $`m=n/3`$ triples. By the [root completion and triple criterion](order-39/README.md) the following results for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155) apply at odd order $`n`$ and at the next even order with that fixed singleton.

A colour succeeds if contracting each triple leaves its matching connected. A layout wins if every colour succeeds. Call a layout eligible if exactly one colour fails, its graph has exactly two components and both contain at least two triples. A **repair** exchanges two ordinary points of different triples to make the failed colour succeed. Its cost counts other colours that then fail.

## Results

At $`n=21,27,33`$ every eligible layout admits a repair of cost at most $`2,3,4`$, respectively.

At $`n=33`$ the following lower bounds hold. Each row counts winning layouts and eligible layouts with at least the stated numbers of repairs of cost at most two. We may name the colours to protect **after seeing the layout**, and the same start works for every choice.

| Layouts per million, at least | Repairs | Preserving any one successful colour | Preserving any two successful colours |
| ---: | ---: | ---: | ---: |
| 472 | 36 | 22 | 8 |
| 2,575 | 34 | 20 | 6 |
| 12,530 | 19 | 5 | — |

In particular, on an eligible start in the first row we can choose two distinct repairs with disjoint sets of newly failed colours. For the second repair, protect any colours broken by the first.

Two further guarantees can use different starts.

* At least **4,649 layouts per million** win or are eligible and admit a repair that creates at most one failure with two or more triples on both sides. All other new failures isolate one of the two changed triples with the root. Several colours may isolate the same triple.
* A rooted triple consists of a colour’s root mate and the ends of one of that colour’s ordinary matching edges. If there are at most **311 distinct rooted triples**, at least **311 layouts per million** win or are eligible and admit a repair of cost at most **one**. This includes any proper redraw of at most eight colours of a [Steiner colouring](#steiner-colourings).

Krystian Boruszewski's [one-failure count](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure) guarantees eligible layouts or wins. His [order-15 theorem](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/swap-protection) guarantees a repair costing at most one at that order, using prices for individual exchanges and matching edges. See also his [order-51 results on protected colours](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/shore-geometry.md) and [sizes of remaining cuts](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/socket-transfers.md).

Here we average the positive excess over a proposed price conditional on a fixed closed support. We combine this with a [sharper starting count](avoidance.md). The order-33 [single-failure example](switch33.md) shows why the choice of start matters. It has no repair costing at most one. A cost-zero repair would yield a win. At orders 33 and 34 a win supplies 22 wild edges by choosing a tree on each triple. The unrestricted conjecture remains open.

## How many exchanges repair the failed colour?

Let $`c`$ be the failed colour and $`X,Y`$ the sets of triples in its two components. Take $`k=\lvert X\rvert\lt\lvert Y\rvert=m-k`$. The root is in the first component exactly when $`\epsilon=k\bmod2`$ is one. Let $`a,b`$ count loops in the respective components.

A repair must cross from $`X`$ to $`Y`$. A crossing exchange repairs $`c`$ exactly when at least one exchanged point is on a nonbridge of $`c`$. Indeed, deleting the two involved matching edges leaves four pieces if both are bridges, too many to reconnect with two edges. Otherwise the two inserted cross edges connect the remaining two or three pieces, including when a deleted edge was a loop. Thus there are

```math
R=9k(m-k)-u_Xu_Y
```

repairs, with $`u_X,u_Y`$ the numbers of ordinary endpoints of bridges in the respective components.

For a component on $`i`$ triples with $`h`$ loops write $`r_i=1+\lfloor i/2\rfloor`$ for its cycle rank. Then $`h\le r_i`$ and its number of ordinary bridge endpoints is at most

```math
U(i,h)=
\begin{cases}
2(r_i+h-1)-1 & i\ \text{odd},
\\ 2\max(0,r_i+h-3) & i\ \text{even}.
\end{cases}
```

For the proof, suppose there is at least one bridge. Contracting the components left after deleting all bridges gives a tree with $`f`$ edges. There are $`\delta=i\bmod2`$ singletons for the root, $`h`$ for the loops and $`s`$ other singletons. Write $`p`$ for the number of nonsingleton components and $`r'_j,d_j`$ for their cycle ranks and incident bridge counts. Each such component has minimum internal degree two and $`d_j\ge1`$. Its size is $`2r'_j+d_j-2\ge2`$, so $`r'_j+d_j\ge3`$. Since

```math
f=\delta+h+s+p-1,\quad
2f=\delta+h+3s+\sum_jd_j,\quad
\sum_jr'_j=r_i-h,
```

we have $`0\le\sum_j(r'_j+d_j-3)=r_i+h+2\delta-3-f`$. The number of ordinary bridge ends is $`2f-\delta`$, as claimed. Set

```math
R_0(a,b)=9k(m-k)-U(k,a)U(m-k,b)\le R.
```

## What can these exchanges break?

For each other colour $`d`$ let $`D_d`$ count exchanges across $`X,Y`$ that break it, including those that do not repair $`c`$. Record

```math
Z_d=(1,z,\ell,h,e)
```

where $`z`$ indicates that the root mate is in $`X`$, $`\ell,h`$ count loops on $`X,Y`$ and $`e`$ counts edges between distinct triples in $`X`$. Every ordinary edge and every root edge belongs to exactly one matching. It follows that

```math
\sum_{d\ne c} Z_d=M(a,b)=
\left(n-1,3k-\epsilon,3k-a,3(m-k)-b,
9\binom k2-\lfloor3k/2\rfloor+a\right).
```

In particular $`c`$ uses $`\lfloor3k/2\rfloor`$ ordinary edges in $`X`$, of which $`a`$ are loops.

If $`L_j`$ repairs cost less than $`j`$, then

```math
j(R-L_j)\le\sum_{d\ne c}D_d.
```

For the guarantee from every eligible layout the [integer checker](repair.cpp) verifies a price vector $`P`$ for each $`m,k`$ with $`60D_d\le P\cdot Z_d`$ on every connected contracted matching with $`k`$ marked triples. The coefficients are given in `direct`. Take $`j=(m-1)/2`$ and put

```math
A=\min_{0\le a\le r_k,\ 0\le b\le r_{m-k}}\bigl(60jR_0(a,b)-P\cdot M(a,b)\bigr).
```

Then $`L_j\ge\lceil A/(60j)\rceil`$. Here are the exact margins and guarantees in increasing order of $`k=2,\ldots,(m-1)/2`$.

| $`n`$ | $`j`$ | $`A`$ | Guaranteed repairs with cost below $`j`$ |
| ---: | ---: | --- | --- |
| 21 | 3 | 780, 210 | 5, 2 |
| 27 | 4 | 3096, 272, 2690 | 13, 2, 12 |
| 33 | 5 | 4060, 1335, 4960, 5120 | 14, 5, 17, 18 |

## Selecting the start at order 33

For each eligible layout consider three tests. Each assigns a number $`V_d`$ to every successful colour $`d`$ and a threshold $`T`$ to the layout. Write $`D'_d`$ for the part of $`D_d`$ in which the new failure has at least two triples on each side. Any newly disconnected colour has exactly two components, since adding an edge between the exchanged positions restores connectivity. Write $`x_+=\max(x,0)`$.

| Test | $`V_d`$ | $`T`$ |
| --- | --- | --- |
| All | $`D_d`$ | $`2R`$ |
| Ordinary | $`D'_d`$ | $`2R`$ |
| Protect | $`D_d+2(D_d-t)_+`$ | $`3R-4t-21`$ |

Here $`t=21,27,32,35`$ for $`k=2,3,4,5`$ respectively. We want a start with

```math
\sum_{d\ne c} V_d\lt T+\eta .
```

The main estimates take $`\eta=0`$. The two additional Protect estimates take $`\eta=6,51`$, and the Steiner application uses a negative value.

* For All, averaging gives a repair that costs at most one. For Ordinary, it gives one with at most one new failure having two or more triples on both sides. A single-triple side must also contain the root by parity. Only the two changed triples can be newly isolated this way.
* For Protect, fix any $`u=0,1,2`$ successful colours $`J`$. Let $`L`$ be the number of repairs costing at most two that preserve them all. Each of the other repairs contributes at least three to the first sum below when failures in $`J`$ are counted with weight three. Hence

```math
3(R-L)\le \sum_{d\ne c}D_d+2\sum_{d\in J}D_d
\le\sum_{d\ne c}V_d+2ut\lt 3R-(4-2u)t-21+\eta .
```

At $`\eta=0`$, using $`t\ge21`$ gives $`L\ge36,22,8`$ respectively. At $`\eta=6`$ these guarantees become $`34,20,6`$. At $`\eta=51`$ the first two guarantees are $`19,5`$.

### A bound on the exceptional layouts

Fix a test and $`k`$. The checker supplies a price vector $`Q`$ and a positive number $`\sigma`$. They are the entries in `table` divided by $`72`$, except that $`t`$ is already integral.

Fix $`c`$ and a set $`S`$ of $`3k`$ ordinary points closed under $`c`$ after adjoining the root if $`k`$ is odd. Such $`S`$ consist of $`\lfloor3k/2\rfloor`$ of its 16 ordinary edges and, in odd parity, its root mate. A uniform layout realizes $`S`$ as a union of $`k`$ triples with probability $`\binom{11}k/\binom{33}{3k}`$. Conditional on realization, the partitions of $`S`$ and its complement are independent and uniform. Use those sides as $`X,Y`$, even for layouts that are ineligible.

For each $`d\ne c`$ use the nonnegative charge $`F_d=(V_d-Q\cdot Z_d)_+`$ when $`d`$ succeeds and zero otherwise. Give $`c`$ charge

```math
F_c=\bigl(\sigma+Q\cdot M(a,b)-T\bigr)_+
```

if both of its sides are connected and zero otherwise. On an eligible layout with failed cut $`c,S`$ and $`\sum_{d\ne c}V_d\ge T+\eta`$,

```math
F_c+\sum_{d\ne c}F_d
\ge\sigma+Q\cdot M(a,b)-T+\sum_{d\ne c}(V_d-Q\cdot Z_d)\ge\sigma+\eta.
```

To bound the conditional expectation of $`F_c`$, distinguish the three positions in each triple. On either side the matching of $`c`$ on the positions is uniform, since permuting the ordinary positions acts transitively even if the root is held fixed. Use the two independent matching counts, grouping connected graphs on each side by loop count and number of ordinary bridge endpoints. This determines $`R`$ and $`F_c`$. The denominator is the number of pairs of matchings on the sides, namely

```math
(3k+\epsilon-1)!!\,(33-3k-\epsilon)!!.
```

Write $`B`$ for the resulting upper bound.

For $`d\ne c`$, write $`z`$ as before and let $`g`$ be the number of ordinary edges of $`d`$ within $`S`$, so $`g=\ell+e`$. Its matching on positions is uniform among all matchings with these $`z,g`$. Permutations within the two sides act transitively, since one may identify the root edge, the internal pairs on each side and then the cross pairs. There is no assumption of independence between colours.

With the choice of the $`k`$ marked triples included, the number of such matchings is

```math
N_{k,z,g}=\binom{11}k
\begin{cases}
3k & z=1
\\ 33-3k & z=0
\end{cases}
\binom{x}{2g}(2g-1)!!\,(y)_u\,(y-u-1)!! ,
```

where $`x=3k-z,\ y=32-x,\ u=x-2g`$, $`(y)_u`$ is a falling factorial and $`(-1)!!=1`$. After choosing the root mate and pairing $`2g`$ marked positions internally, inject the remaining marked positions into the unmarked ones, then pair the leftovers.

The checker sums $`F_d`$ over connected matchings with each $`k,z,g`$ and all markings. Dividing by $`N_{k,z,g}`$ gives the conditional expectation, since all markings are equivalent under permutations of triples. Let $`A(z,g)`$ bound **32 times** this expectation from above.

### Averaging the signatures by alternating cycles

For fixed ordered colours $`c,d`$, now average $`A(z,g)`$ over all closed supports $`S`$ for $`c`$ of this size. The union of the two matchings is a union of alternating cycles. Each contains at least two edges of $`c`$ because the matchings are edge-disjoint. Put the cycle through the root first. Orient it starting at the root along its edge of $`c`$. Index all 17 edges of $`c`$ consecutively in cycle order starting with edge 0 at the root. Let $`j(i)`$ be the next index on the same cycle, so the edge of $`d`$ after edge $`i`$ joins its final point to the first point of $`j(i)`$.

For $`i>0`$, set $`s_i=1`$ if edge $`i`$ is chosen for $`S`$ and zero otherwise. Set $`s_0=\epsilon`$ to indicate the presence of the root mate of $`c`$. The edge of $`d`$ with $`j(i)=0`$ meets the root, giving $`z=s_i`$ for that index. All other edges of $`d`$ are ordinary. Thus

```math
g=\sum_{i:\,j(i)\ne0}s_i s_{j(i)}.
```

The checker averages $`A(z,g)`$ over all choices of $`\lfloor3k/2\rfloor`$ indices among $`1,\ldots,16`$. Only the cycle lengths and which cycle contains the root matter. It takes the largest average $`C`$ over all 176 possibilities, enumerating the number of $`c`$-edges on the first cycle and then the remaining counts in nondecreasing order. Each of the 32 colours $`d\ne c`$ contributes at most $`C/32`$ on average over $`S`$. All supports have the same probability of realization, so $`C`$ bounds the required average of the sum.

By the charge lower bound and a sum over $`c,S`$, the number of exceptional eligible layouts in parts per million is at most

```math
\sum_{k=2}^5\left\lceil
\frac{10^6\cdot33\binom{16}{\lfloor3k/2\rfloor}\binom{11}k (B+C)}
{\binom{33}{3k}(\sigma+\eta)}
\right\rceil.
```

Here $`B,C,\sigma`$ depend on the test and $`k`$. The checker rounds $`B,A(z,g),C`$ upwards in units of $`1/72000`$. The totals are as follows.

| Test | $`k=2`$ | $`3`$ | $`4`$ | $`5`$ | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| All | 66387 | 14732 | 12117 | 7751 | 100987 |
| Ordinary | 38161 | 8660 | 6350 | 4050 | 57221 |
| Protect | 44931 | 9208 | 6976 | 4461 | 65576 |
| Protect, $`\eta=6`$ | 41902 | 8664 | 6581 | 4222 | 61369 |
| Protect, $`\eta=51`$ | 27830 | 6003 | 4617 | 3010 | 41460 |

By the [starting count](avoidance.md), twice the winning probability plus the eligible probability is at least 66,520 per million, rising to at least 101,610 when there are at most 311 distinct rooted triples. Use the latter for All. Subtract the exceptional total and divide by two for the stated guarantees. The All bound here exceeds the general starting count. The [refinement using repeated triples and marked blocks](cost-one.md) removes the extra hypothesis for cost one.

## Steiner colourings

In a Steiner triple system on 33 points each pair lies in a unique block of size three. Colour each pair by the third point of its block. For each colour, the blocks through that point pair the other 32 points. Complete the matching by joining the point to the root. Each block gives the same rooted triple in all three colours, so there are $`528/3=176`$ distinct rooted triples. Changing eight colours adds at most $`8\cdot16`$ new triples, giving at most 304.

In the original colouring, any repair isolating a triple with the root would break at least three colours. Thus every repair of cost one leads to another eligible layout, and reversing it is again a repair of cost one.

At least **7,498 layouts per million** win or are eligible and have **at least 19 repairs of cost at most one**. Indeed, apply All with $`\eta=-36`$. At most 18 such repairs would force $`\sum_{d\ne c}D_d\ge2(R-18)`$. The same charges work because $`\sigma>36`$ in all four rows. Multiply the four bounds for All from the table by $`\sigma/(\sigma-36)`$, using $`72\sigma=4056,5364,5796,6232`$ respectively, and round up. This gives $`183925,28508,21920,13271`$ with sum $`247624`$. Subtract from the starting count of $`262620`$ and divide by two.

Moreover, if such a colouring has no winning layout, it has a nonempty family of eligible layouts in which every member has at least **nine distinct repairs of cost one** leading to other members. Join two eligible layouts when one is obtained by such a repair from the other. Each exchange changes exactly two triples. These triples determine which pair was affected, and each replacement triple keeps a pair from exactly one of the original triples. Thus distinct repairs give distinct neighbours.

Write $`L`$ for the degree, which counts all repairs of cost at most one since there is no win. For the failed cut at an eligible layout the All charge satisfies

```math
\frac1\sigma\sum_dF_d
\ge1+\frac{\sum_{d\ne c}D_d-2R}{\sigma}
\ge1-\frac{2L}{\sigma}
\ge1-\frac{6L}{169}.
```

Here $`\sigma\ge4056/72=169/3`$. Set this normalized charge to zero on other layouts. Its expectation is at most $`100987/10^6`$ by the same sum over realized supports used for All, since each eligible layout has a unique failed cut and all charges are nonnegative. The eligible probability is at least $`262620/10^6`$ in the absence of a win. The mean degree is therefore at least

```math
\frac{169}{6}\left(1-\frac{100987}{262620}\right)>17.
```

Delete vertices of degree at most eight while possible. The graph starts with more than eight edges per vertex, so the deletions cannot empty it.

## Replaying the checks

Run these commands from this directory using Python 3 and GCC or Clang with 128-bit integers. They check the [two examples](switch33.md#two-examples), the [starting count](avoidance.md) and the repair estimates above.

```sh
python3 switch33.py
g++ -std=c++17 -O3 -Wall -Wextra -Werror avoidance.cpp -o avoidance
./avoidance
g++ -std=c++17 -O3 -Wall -Wextra -Werror repair.cpp -o repair
./repair
```

The checker builds connected contracted multigraphs with ordinary vertices of degree three. For an odd number of ordinary vertices start at the root, of degree one. With an even number there is no root, so start at the first ordinary vertex. Process vertices in order of discovery. At vertex $`i`$ complete the remaining incident edges in nondecreasing order of their other ends, allowing a loop, already discovered vertices and the next unused vertex. Discard a branch if all discovered vertices are full before the graph is complete.

In a graph with labelled triples, discover new neighbours in increasing order of their labels at each vertex. This produces a unique record in the search. If $`v`$ new neighbours are found among $`w`$ unseen labels at a step, the record allows $`\binom wv`$ choices of their labels. Multiply these factors over steps. To count matchings on the positions, multiply also by $`6`$ per triple, dividing by two per loop and by the factorial of each edge multiplicity between distinct vertices. Indeed each ordinary vertex assigns three incident ends to three distinct positions. Each loop allows interchanging its ends and each family of parallel edges allows permuting those edges. The total weight is checked independently by subtracting matchings with a proper first component, grouped by the number of its ordinary vertices.

For a connected graph enumerate vertex subsets avoiding the starting vertex. Each boundary of size one gives a bridge, counted once. For a boundary of size two say the edges are $`xy,ab`$ with $`x,a`$ on one side. Exchanging the endpoints at $`x,b`$ or at $`y,a`$ closes the cut, excluding any exchange moving the root. Conversely a disconnected result must have such a cut, as only the two switched edges change and both must originally cross it. Adding an edge between the two exchanged positions reconnects the result, since it lets a path simulate each original edge. Thus each damaging exchange creates exactly two components and is counted once. For each choice of $`k`$ marked triples retain only the exchanges between marked and unmarked triples to obtain $`D_d`$, and also count those leaving at least two triples on each side for $`D'_d`$.

The prices are fixed integer inputs. Clear1nsight used OpenAI Codex to develop these three notes, implement the checks and construct the examples. A separate Codex review recomputed the exchanges by direct connectivity tests, checked the convex envelopes for the starting count and reproduced the signature counts by combining the possibilities on each alternating cycle. These are written arguments with finite checks. No Lean verification is claimed.
