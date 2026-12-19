# Short words in the kernel

[Code reconstruction](README.md) · [Certificate](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-seven-code/cuts.txt) · [Replay](check.py)

Throughout $`K=\ker(I+2A-J)`$ over $`\mathbb F_7`$. Let $x$ be a word, $s$ its sum and $`c=4s`$. Let $n_i$ count sites of symbol $i$. For a vertex of symbol $a$, let $d_i$ count neighbors with symbol $i$. Indices range from 0 through 6 unless specified. Then

```math
\sum_i d_i=14,\qquad 0\le d_i\le n_i-[a=i],\qquad
\sum_i i d_i\equiv3a+c\pmod7 .
```

## Local support bound

For each of the fourteen neighbors, list the nonzero symbols among its neighbors other than the original vertex. Across these fourteen lists, a nonzero symbol $b$ occurs exactly

```math
m_b=2(n_b-[a=b])-d_b
```

times. Indeed each other site of symbol $b$ is reached twice if nonadjacent and once if adjacent.

The $d_j$ lists at neighbors of symbol $j$ have sums $`r_j=3j+c-a`$ modulo seven. If this residue is nonzero, all of these lists are nonempty. At most $`m_{r_j}`$ can be singletons. Consequently

```math
\sum_{j:r_j\ne0}\bigl(d_j+\max(0,d_j-m_{r_j})\bigr)
\ \le\ \sum_{b=1}^6 m_b .
```

For a histogram $n$, enumerate the profiles $d$ meeting these conditions for every occupied $a$. If any occupied symbol has no profile this histogram is impossible. The checker need not test the bound on $d_0$, since $`n_0\ge84`$ and $`d_0\le14`$.

## Global bounds

For nonzero indices $i,j$ use the following functions on a single profile. Their sums over the 99 sites are exact.

| Name | Value | Sum |
| --- | --- | --- |
| `Ni` | $d_i$ | $14n_i$ |
| `Eij` | $`[a=i]d_j-[a=j]d_i`$ | 0 |
| `Pij` | $`d_i(d_j-[i=j])+[a=i]d_j`$ | $`2n_i(n_j-[i=j])`$ |

The last line counts ordered distinct pairs by a common neighbor, then adds adjacency. The other two follow from regularity and edge reversal.

Each line of [cuts.txt](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-seven-code/cuts.txt) gives an integer linear combination $F$ followed by a colon and the histograms to which it applies. Each string of six hexadecimal digits records $`n_1,\ldots,n_6`$ in order. For each listed histogram the verifier checks

```math
\sum_{a:n_a>0} n_a \min_{d\text{ allowed at }a} F(a,d)
\;>\;\text{prescribed sum of }F.
```

No actual choice of the 99 profiles can give this strict inequality. The directions were found by linear programming and integer rounding. The checker uses Python integers, with no optimizer, to test every certificate and check coverage.

## Finite result

Scale to $`c=1`$ when possible. Otherwise choose the lexicographically largest tuple under the six scalings of the nonzero symbols. For weights 1 to 15 inclusive the checker generates **9,071** such histograms. The local test removes 5,147. The 465 directions remove 3,911 more. The full list left by this screen is below, using decimal entries. These are necessary possibilities only.

```text
weight   n1 n2 n3 n4 n5 n6
   9      9  0  0  0  0  0
  12      6  0  0  0  0  6
  14      6  1  0  0  1  6
  14      7  0  0  0  0  7
  15      0  1  0 14  0  0
  15      3  0  0 12  0  0
  15      3  0  6  0  6  0
  15      3  6  0  0  0  6
  15      7  0  2  6  0  0
  15      8  0  0  0  1  6
  15      9  2  0  0  0  4
  15     10  0  1  0  0  4
  15     12  0  0  0  0  3
```

In particular a word with a single 4, $`14-b`$ ones and $b$ minus ones has $b=0$ or $b=10$ after testing all fifteen possibilities against this list up to scaling.

## Interpreting small supports

At weight 9 the nine ones have inside degrees 4 and the outside degrees into this set are 1 by the total degree count. The common-neighbor numbers inside are therefore those of $`\mathop{\mathrm{srg}}(9,4,1,2)`$. To see the grid, fix one vertex. Its four neighbors split into two edges. The four remaining vertices see one endpoint of each edge in the four possible ways. Each of these four is adjacent to both others that agree with it at one endpoint, since its two incident edges to the original neighbors need triangle tips. This gives the rook graph. Conversely any induced such grid saturates every internal pair count. Each exterior site sees at most one grid point, hence exactly one by counting. Its indicator lies in $K$.

For the other three patterns of weight at most 14 take the integer representatives in $`[-3,3]`$, giving a vector $t$ of sum zero and square 12, 20 or 14. The projections
```math
u=(3I-A)t/7,\qquad v=(4I+A)t/7
```
are integral since $`t\bmod7\in K`$. They sum to $t$ and are orthogonal with eigenvalues $-4$ and 3.

Here are the short-vector bounds used in this argument, following [Davis on the negative eigenspace](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/level_seven.md) and [the positive eigenspace](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/positive_lattice.md).

* A nonzero integral negative eigenvector has square at least 14. Its sum vanishes. A coordinate of magnitude at least two forces opposite mass at least eight, hence square at least 18. Otherwise both signs occupy the same number $h$ of sites. Each site sees at least four opposite sites, so $`6h\le2\binom h2`$ by counting pairs with an opposite common neighbor. Thus $`h\ge7`$. At square 14 equality forces each sign independent, four opposite neighbors at each supported point, and both common neighbors of every same-sign pair on the opposite side. No exterior point sees two sites of the same sign.
* A nonzero integral positive eigenvector has square at least 12. Each sign induces a graph of spectral radius at least three by testing on its positive magnitudes. On at most five vertices this is impossible. With maximum degree four the graph lies in the cone over two disjoint edges, of radius $`(1+\sqrt{17})/2`$. Otherwise equality would require a cubic component, necessarily a forbidden four-clique on so few vertices.

Thus at most one projection can be nonzero. At weight 12 the two signs are six-sets in a positive eigenvector. Each side has internal degrees $`d_i\ge3`$. With $e$ edges on that side,

```math
6e-36\le\sum_i\binom{d_i}2\le30-e .
```

Indeed $`\binom d2\ge 3+3(d-3)`$ for $`d\ge3`$. Thus $e=9$, all degrees are three and the sides are anticomplete. A cubic graph on six vertices is a prism or $`K_{3,3}`$ by taking complements. The latter violates the common-neighbor bound. At exterior vertices the counts into the two prisms are equal. Conversely these conditions give an integral positive eigenvector and hence a kernel word.

At weight 14 the two unit sides give an integral eigenvector of one of the two signs. In the mixed pattern with two coordinates of magnitude two, the negative eigenvalue would require a site of magnitude two to see the entire opposite support. Any other site of its sign would have to see opposite mass at least four, impossible with only two common neighbors and only one opposite coordinate of magnitude two. Hence the eigenvalue is positive. Each doubled site sees all six single sites of its own sign and no opposite site. Each single site needs a second same-sign neighbor, so the six singles pair up and have no opposite neighbors.

## An affine equality test

This is the small extra check for the [nonnegative lift](README.md#eliminating-the-other-weight-15-pattern-from-the-coset). Renumber the three positive classes $1,2,3$ in order of decreasing value $`3,2,1`$ of $z$. Their sizes are $`3,6,6`$, with 84 zero sites. Write $`(a,b,c)=(d_1,d_2,d_3)`$. The local equation is now an ordinary integer equation

```math
3a+2b+c=3z_i+3
```

at site $i$. Use the score

```text
N1 - 7 N3 - E12 - 3 E23 + 7 P11 - 4 P12 - 6 P13 + P22 + 8 P23 + 4 P33
```

and add the constant $`-1,4,1,2`$ according to class $`0,1,2,3`$ respectively. The prescribed sum is zero. Direct substitution in all 30 profiles allowed by the integer equation and class sizes gives nonnegative scores, with zero only on

```text
class 0    (0,1,1) or (1,0,0)
class 1    (2,2,2)
class 2    (1,3,0)
class 3    (1,0,3)
```

Consequently classes 1 and 2 together have four neighbors per site inside and one per site outside, as required.
