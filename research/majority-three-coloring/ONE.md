# At most one majority violation in every tournament

**Theorem.** Every finite tournament admits an equitable three-coloring with at most one vertex having more than half of its out-neighbors of its own color. Such a coloring can be found in deterministic polynomial time.

Equitable means that the sizes of the color classes differ by at most one. No minimum outdegree is required. The proof gives no bound on the excess at the exceptional vertex. The [unrestricted tournament question](https://arxiv.org/pdf/1608.03040v1#page=7) asks for zero exceptions.

The [earlier argument](README.md) of OpenAI Codex and Cinna Davis gives two exceptions in general and one for minimum outdegree at least 12. We keep their random permutations of consecutive triples, generating polynomial and tail estimate. We use two further facts together. Every edge contributes a win and a loss, so we can adjust the failure probabilities by equal and opposite amounts. Also, every initial segment on **either** side of a vertex, read outwards, restricts the possible pattern of wins.

## Order and distribution

Order the original tournament so that moving any single vertex to any position cannot increase the number of arcs pointing toward earlier vertices. Append new vertices one at a time, each beating every predecessor, until the order has length divisible by three and at least 63. All added arcs point toward earlier vertices, so the order still has the required property.

Read the vertices before a given vertex $v$ from nearest to farthest. On every prefix the number of wins of $v$ is at least its number of losses. Otherwise moving $v$ before that prefix would improve the order. On the other side, read from nearest to farthest again. Now the number of losses is at least the number of wins on every prefix, by moving $v$ later.

Number consecutive triples from $i=0$, with positions $r=0,1,2$ within each triple. Give each triple an independent uniform permutation of the colors. Each vertex beats its immediate predecessor, so the internal outdegrees in position order are either $(0,1,2)$ or $(1,1,1)$. Write $c$ for the internal outdegree of the vertex under consideration. Let $a,b,f$ count other triples in which it wins against exactly one, two or three vertices respectively. Its total outdegree is $d=a+2b+3f+c$. Given its color, the number $X$ of same-color wins has generating polynomial

```math
\mathbb E[z^X]=\frac{z^f(2+z)^a(1+2z)^b}{3^{a+b}}.
```

Write $p(a,b,f,c)=\Pr(X\gt d/2)$. Thus we take the top $\max(0,a+b+f-\lfloor d/2\rfloor)$ coefficients of $(2+z)^a(1+2z)^b$ and divide their sum by $3^{a+b}$.

## Canceling weights

Put $K=21$ and $M=10^9$. On the first $3K$ positions $u=3i+r$, assign a symmetric integer $W_{uv}$ to each pair in different triples. Use the 1,890 entries of [one-weights.txt](one-weights.txt) in lexicographic order of $(u,v)$ with $u\lt v$, skipping pairs within the same triple and ignoring line breaks. All other weights are zero. The indices here are actual positions in the order, including in cyclic triples.

For each of these pairs add $W_{uv}/M$ to the winner's failure probability and subtract it from the loser's. The adjusted quantities sum to exactly the original expected number of failures. We only bound their sum, so individual adjusted quantities can be negative.

### The two interval checks

For a vertex in triple $i\lt K$, scan the other weighted triples to its left and right separately, starting at the nearest on each side. On the left keep the surplus of wins over losses, and on the right the surplus of losses over wins. Include the appropriate part of the source's own triple first. The starting surpluses in position order are as follows.

| Internal degrees | Left | Right |
| --- | --- | --- |
| $(0,1,2)$ | $(0,1,2)$ | $(2,1,0)$ |
| $(1,1,1)$ | $(0,1,0)$ | $(0,1,0)$ |

For each subsequent triple try the eight possible win patterns, scanning positions $2,1,0$ on the left and $0,1,2$ on the right. Reject a pattern if the running surplus becomes negative at **any** position. For each win add the corresponding integer weight and for each loss subtract it, on both sides.

After $t$ triples on one side, keep just the largest weight sum at each count vector $(a,b,f)$ for that side. This loses no possible maximum. Relative to the starting surplus, the current change on the left is $2(a+2b+3f)-3t$, and on the right it is the negative of that expression. The available continuations therefore depend only on the counts at that stage.

### Accounting for the other triples

Combine one terminal state from each side by adding their counts and weight sums. For these combined counts let $T_c(a,b,f)$ be the largest value of $\lceil M p(a',b',f',c)\rceil$ over

```math
a'\ge a,\quad b'\ge b,\quad f'\ge f,\qquad
a'+2b'+3f'+c\lt260,
```

with zero allowed. This accounts for any additional wins in the unweighted triples when $d\lt260$. At $d\ge260$ it still upper-bounds the zero probability contribution used in this finite part. We charge the omitted probability separately below.

Add $T_c(a,b,f)$ to the combined weight sum. The maximum over pairs of states bounds this vertex's adjusted contribution in units of $1/M$. Different rows may take incompatible maxima, which only increases the upper bound. For each triple sum the three row bounds in each possible internal orientation and use the larger sum.

The [checker](check_one.py) builds $T$ by recording all counts with $d\lt260$, capping each coordinate at $K-1$, then taking suffix maxima on all three coordinates. Since every query coordinate is at most $K-1$, capping preserves every comparison used by the maximum. Its bound for the first $K$ triples is $1879491029/M$.

## Unweighted range and tail

Write $e$ for wins in strictly earlier triples and $w$ for wins against the $r$ predecessors in the vertex's own triple. The left interval bound gives $3i+r\le2(e+w)$. Since $2w-r\le c$ and $e\le\min(d-c,i+b+2f)$, we get

```math
3i\le2d-c,\qquad i\le2b+4f+c.
```

For each $K\le i\lt160$ and each $c$, take the largest rounded-up probability in units of $1/M$ compatible with these inequalities and $d\lt260$, allowing zero. The checker stores each case at the largest allowed index capped at 159 and takes suffix maxima. For each triple it again uses the larger sum for the two orientations. These bounds are nonnegative, so they also cover absent triples. Their sum is $77404963/M$.

A triple containing $s$ wins contributes a factor at most $1+s/3\le(4/3)^s$ to $\mathbb E[2^X]$. Markov's inequality gives $p\le(8/9)^{d/2}$. Charge at most $480(8/9)^{130}$ for degrees at least 260 among the first 160 triples. On later triples use $d\ge3i/2$ and $(8/9)^3\lt(11/12)^4$ to sum a geometric series. The two omitted contributions total at most

```math
480(8/9)^{130}+36(11/12)^{160}\lt 1399/10^7.
```

Using the exact rational tail in the checker, the expected number of failures is below $1.9570359$. Thus the chance of at most one failure is greater than $1-1.9570359/2\gt0.0214$. Removing the appended suffix leaves the original out-neighborhoods unchanged. There are complete triples and at most one partial triple among the original vertices, so their coloring is equitable.

## Finding the coloring

Start from any order. While an improving single-vertex move exists, make one. Each move increases the integer objective, which is bounded by the number of edges. Testing all moves takes polynomial time.

Now fix the triple permutations one by one. For each of the six possible choices compute the conditional expected number of failures. At any vertex, condition on its color, averaging over the three colors if its own triple is still unfixed. The fixed triples contribute a known number of same-color wins. The other unfixed triples use the same generating polynomial as before. All these probabilities can be computed with polynomially many integer operations on numbers with polynomially many bits. Keep a choice with the smallest conditional expectation. The mean of the six choices was the previous expectation, so the expectation never increases. At the end it is an integer below two.

[construct_one.py](construct_one.py) implements this algorithm. Supply the outgoing bit masks in vertex order, with bit $j$ recording a win against vertex $j$, numbered from zero. For instance, run `python3 construct_one.py 2 4 1` on a directed triangle. The program counts failures only among the original vertices. Dummy vertices never contribute to an original vertex's wins, so the same expectation argument applies without explicitly storing them.

## Checking the bound

Run `python3 check_one.py` with [one-weights.txt](one-weights.txt) beside it and assertions enabled. The weights were obtained by numerical optimization of a smoothed sum of row bounds and rounding. The verifier uses only integer and rational arithmetic. The calculation does not depend on reproducing the optimization. See [the review record](README.md#follow-up-on-issue-1762) for scope and attribution.
