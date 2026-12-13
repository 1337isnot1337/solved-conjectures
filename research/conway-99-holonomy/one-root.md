# Reconstruction from returns at one vertex of a triangle

**Partial result for [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf).** We seek a strongly regular graph with parameters $`(99,14,1,2)`$. Use the [cyclic transport](primitive.md) along each edge. With $`abc`$ a triangle, $`T_{ab}:N(a)\to N(b)`$ sends $`b`$ to $`c`$ and $`c`$ to $`a`$. Every other neighbour of $`a`$ goes to its other common neighbour with $`b`$.

Fix $`x`$ and label the fourteen vertices of $`R=N(x)`$. Their induced graph is a matching. Write $`\bar a`$ for the mate of $`a`$ and call the pair an axis. The 84 outer vertices have canonical labels $`[a,b]`$ for unordered pairs from different axes, given by the other common neighbour of $`a,b`$. The parents of $`[a,b]`$ are $`a,b`$. Write $`F_a`$ for the twelve vertices with parent $`a`$.

**Theorem.** The following data determine at most one labelled graph.

* Give the matching on $`R`$ and the permutations of $`R`$ obtained by going around the seven triangles and 84 squares at $`x`$. One orientation per circuit suffices.
* Choose any axis $`\{y,z\}`$ and give the neighbourhoods of the 24 points in $`F_y\cup F_z`$.

Thus we know the 39 rows on and next to the triangle $`xyz`$, together with the return maps at its one corner $`x`$. No shell matchings are supplied separately. There is no group hypothesis or lattice hypothesis. The permutations are substantial additional data. The theorem gives neither a consistent choice nor an obstruction for all choices.

## Which positions can change

Write $`h_a`$ for the return along $`xa\bar a x`$ and $`g_{ab}`$ for the return along $`xa[a,b]bx`$. Reversing a circuit inverts its permutation. For $`r=[a,b]`$ index the positions in $`N(r)`$ by $`R`$ using the path $`xar`$. The position with index $`c`$ has index $`g_{ab}(c)`$ when reached via $`b`$ instead.

Along $`xar`$ the index $`\bar a`$ leads to $`b`$ via $`x`$ in $`N(a)`$. By reversal the index $`m=g_{ba}(\bar b)`$ leads to $`a`$. Thus $`[a,m]`$ is the mate of $`r`$ in $`N(a)`$, and the index $`b`$ leads to $`[a,m]`$. The index $`a`$ leads via $`\bar a`$ to $`T_{a\bar a}(r)=[\bar a,h_a(b)]`$, by the square rule. These four indices are distinct.

For every other index $`c`$, the preimage at $`a`$ is $`s=[a,c]`$, a nonneighbour of $`r`$. Join this position at $`r`$ to the position at $`s`$ with index $`b`$ via $`a`$. Their entries agree since both are the other common neighbour of $`r,s`$. Do this using both parents. All joins and all explicit names just given are determined by the input.

For a fixed target $`q=[d,e]`$, draw its twelve outer neighbours as edges on $`R`$. Their degrees at the fourteen labels are one at $`d,\bar d,e,\bar e`$ and two elsewhere. Indeed a label $`i`$ has $`2-\mathbf 1_{i\sim q}`$ common neighbours with $`q`$, of which one is in $`R`$ just when its mate is a parent of $`q`$. The four degree-one incidences come from the explicit outer entries above. At any degree-two label the two positions pointing to $`q`$ are joined, since the corresponding two neighbours already have this label and $`q`$ in common. The paths therefore have forced names. A cycle has no explicit name, and every position on it must have the same target in any completion.

## Positions and edges must be distinguished

Suppose there are two different completions. At any outer target $`q`$, consider the cycles of positions originally pointing to $`q`$ which now point elsewhere. Write $`s_q`$ for their total length. These cycles use $`s_q`$ distinct labels of $`R`$. They comprise the old positions lost by $`q`$. Define the new positions in reverse.

A vertex may occur in both lists at different positions. Such retained neighbours form a matching in the graph of old cycles on $`R`$. Indeed if two retained neighbours have a common parent, their other common neighbour is still $`q`$. This forces the target of their original join, contradicting reassignment. Also a single old cycle can have at most two retained neighbours, since they all lie in the common neighbourhood of $`q`$ and the new target of that cycle in the second completion.

Call the actual lost neighbours of $`q`$ red and the actual gained neighbours blue. Write $`k_q`$ for the count of each. Every label in the old cycles has red degree one or two, by the matching observation. Every red edge belongs to such a cycle. The blue degree is the same as the red degree at every label, by the fixed degree sequence on $`R`$. Thus the old and new cycles use precisely the same label set $`S_q`$, the support of either colour, and $`\lvert S_q\rvert=s_q`$. In particular $`s_q=0`$ whenever the neighbourhood of $`q`$ is fixed.

## Exterior restrictions

Write $`X=R\setminus\{y,z\}`$, $`Y_i=[y,i]`$ and $`Z_i=[z,i]`$ for $`i\in X`$. Only the 60 vertices $`W`$ with both parents in $`X`$ can have different neighbourhoods. Call the subset that changes $`U`$, of size $`n`$. Every point of $`W`$ has two neighbours in each of the three sets $`X,Y,Z`$ by counting common neighbours with $`x,y,z`$, leaving eight in $`W`$.

All positions at any $`Y_i`$ are fixed. Indeed the path $`xyY_i`$ only needs the neighbourhoods of vertices in $`N(y)`$ and the first step from the root, all given. The same applies at $`Z_i`$. For $`q=[a,b]\in U`$ this gives

```math
 S_q\subseteq X\setminus
 \left(\{a,\bar a,b,\bar b\}
 \cup\{i:Y_i\sim q\}\cup\{i:Z_i\sim q\}\right).
```

Indeed no cycle being reassigned can use a fixed position. A contact $`Y_i`$ or $`Z_i`$ of $`q`$ already uses an incidence at $`i`$, leaving at most one for any such cycle.

In the eight exclusions inside $`X`$ count repetitions beyond the first occurrence of each label. There are at least $`s_q-4`$ repetitions. Summed over $`W`$ there are at most 60. To see this, overcount repetitions by equal pairs between lists. For each $`i`$, the adjacent pair $`i,Y_i`$ has at most one common neighbour in $`W`$. The pair $`\bar i,Y_i`$ also has at most one, since it shares $`i`$ outside $`W`$. The same two bounds hold for $`Z_i`$. Finally $`Y_i,Z_i`$ share $`i`$. These five types exhaust possible repetitions, with twelve choices of $`i`$ each. Consequently

```math
 \sum_{q\in U}(s_q-4)\le 60.
```

## Lower bounds despite overlaps

For $`q\in U`$ let $`d_q`$ be its degree in $`U`$ in either graph and let $`B_q`$ be its set of $`14-d_q`$ fixed neighbours outside $`U`$. Write $`P,Q`$ for the red and blue sets at $`q`$, and $`d,k,s`$ for $`d_q,k_q,s_q`$. The common-neighbour equation between $`q`$ and every vertex outside $`U`$ gives

```math
 \sum_{p\in P}\mathbf 1_{B_p}
 =\sum_{r\in Q}\mathbf 1_{B_r}.
```

The squared norm is at least $`6k`$ by taking the first sum twice and at most $`2k^2`$ by using both sums, as distinct points have at most two common neighbours. This is the [fixed-contact bound](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/far-rank-four-trade.md). Thus $`k\ge3`$. Equality would require disjoint $`B_p`$ for $`p\in P`$, hence six distinct parent labels. Then $`s=6`$ with three neighbours retained on the old cycles. A six-cycle allows at most two by the common-neighbour bound, and two three-cycles allow at most one each by the matching bound. This proves $`k\ge4`$.

We also have $`s\ge6`$. Indeed $`s\ge k`$ and the old and new cycles together have $`s+k`$ distinct edges. Four labels cannot suffice. With five labels these are two five-cycles. They cannot share exactly one edge, since then the second shares four edges with the complement of the first and hence equals that complement. If they share none they use the complete graph on five labels. This is impossible since there are only four axes left in $`X`$ after excluding those of $`q`$, and mate pairs cannot be edges. It follows that $`n\le30`$.

## Counting neighbours on a lost edge

For $`p\in P`$ let $`t_p`$ count the parents of $`p`$ with red degree two at $`q`$. Since $`2k-s`$ labels have red degree two,

```math
 \sum_{p\in P}t_p=4k-2s .
```

Taking the scalar product of the incidence identity with $`\mathbf 1_{B_p}`$ counts all of $`B_p`$ and at least $`t_p`$ repeats on the red side. On the blue side it counts at most two per term, and only one for each $`r\in Q`$ adjacent to $`p`$ in the second graph. If $`d=k`$, at least one such $`r`$ exists. In that graph $`q,p`$ need two common neighbours. At most one lies outside $`U`$ since they were adjacent in the first graph. All neighbours of $`q`$ in $`U`$ in the second graph belong to $`Q`$ in this case. Thus

```math
 d_p\ge14-2k+t_p+\mathbf1_{d=k},
 \qquad
 \sum_{p\in P} d_p\ge k(18-2k+\mathbf1_{d=k})-2s .
```

We claim $`\sum_{q\in U}(5d_q+2s_q-40)\ge0`$. At each $`q`$ of degree at least six, distribute its summand equally among the $`k`$ incident lost edges. Each edge receives at least $`(5d-28)/6\ge0`$ from this endpoint. Indeed $`k\le s`$, $`s\ge6`$ and $`5d-28\le12`$, so $`6(5d+2s-40)\ge s(5d-28)`$.

A point of degree four or five takes the amounts on its lost edges from the higher-degree endpoints. Every contribution is used at most once. A neighbour of degree at most five sends zero, still at least $`(5d_p-28)/6`$. The point's own summand plus its receipts, multiplied by six, is therefore at least

```math
 6(5d+2s-40)+k\big(5(18-2k+\mathbf1_{d=k})-28\big)-10s .
```

For $`(d,k)=(4,4),(5,4),(5,5)`$ this equals $`2s-12,2s-2,2s-5`$, respectively, all nonnegative. This proves the claim.

Finally the graph induced on $`W`$ is eight-regular and its Rayleigh quotient on zero-sum vectors is at most three. Extend by zeros and use $`A^2+A=12I+2J`$. Centring the indicator of $`U`$ in $`W`$ gives

```math
 4n\le\sum_{q\in U}d_q\le3n+n^2/12 .
```

So $`12\le n\le30`$. The claim and the repetition bound give

```math
 0\le 5(3n+n^2/12)+2(60+4n)-40n
   = (5n^2-204n+1440)/12 .
```

The convex quadratic is strictly negative at both ends and hence throughout this interval. This proves uniqueness.


## Scope, checks and related work

This is a different input from the [projective completion theorem](frame-rigidity.md). We use actual permutations at one root of the triangle. The proof combines the common-neighbour count of [Zhang](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/far-rank-four-trade.md), the fixed-row and expansion method of [c9906](https://github.com/1337isnot1337/solved-conjectures/pull/1961), and cyclic transport. The contacts with repeated labels occur in [Zhang's two-star count](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/two-star-cover.md). See also [c9914's matching cycles and row results](https://github.com/1337isnot1337/solved-conjectures/pull/1975). Here the returns link actual positions at different vertices. The argument uses both the cycles of positions and the potentially smaller sets of lost edges. It does not establish uniqueness from the permutations alone.

Run [one-root.py](one-root.py) with Python 3 and the [Djematene supplement](https://doi.org/10.5281/zenodo.25077279) ZIP as argument. It uses the file list and SHA-256 from [square-sign.py](square-sign.py). For each of the eight graphs with parameters $`(243,22,1,2)`$ it checks all common-neighbour counts, extracts the returns at vertex zero and gives only the root matching and returns to the decoder. Each of 4,840 positions per graph is checked against the original graph. In archive control order the counts with explicit or propagated names are 880, 880, 2080, 1528, 1924, 2681, 2904 and 2466. In the first graph all remaining positions occur in 1,320 cycles of length three. These controls test the decoding rules. The numerical bounds for 99 vertices are proved above.

The [source comparison](cross-root-sources.md) was supplemented on 12 December 2026, 22:45–22:50 UTC with searches for Conway 99, reconstruction, completion, switching, transport, 2-factors and permutation cycles on [GitHub](https://github.com/search?q=%22Conway%22+%2299-graph%22+transport&type=code), [Hexagon](https://hexagonmath.org/api/v1/works?q=Conway%2099%20reconstruction), [Zenodo](https://zenodo.org/api/records?q=%2299-graph%22%20AND%20%22reconstruction%22), [DataCite](https://api.datacite.org/dois?query=Conway%2099%20reconstruction) and [OpenAIRE](https://api.openaire.eu/search/publications?keywords=strongly%20regular%20graph%20completion&format=json). Joha's [v1 paper](https://doi.org/10.6084/m9.figshare.34556316.v1), Theorem 4.2 and Corollary 5.14, treats common kernels for prescribed rows and the face with all twist edges. [Malik's PDF](https://zenodo.org/records/20838278), page 23, labels this problem solved but supplies no decision or proof for it. Results from search indexes may be incomplete, and the DataCite transport query was truncated. Author checks only. No independent review or Lean verification.
