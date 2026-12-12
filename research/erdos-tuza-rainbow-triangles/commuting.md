# Commuting color matrices force the rainbow triangle pair

**Theorem.** In a completely balanced coloring of $K_{6d+1}$ let $A_0,\ldots,A_5$ denote the symmetric adjacency matrices of the six colors. If they commute pairwise, then for all sufficiently large $d$ there are two vertex-disjoint triangles using all six colors between them.

The hypothesis does not require a transitive group action, a bound on the number of eigenvalues, or closure of the span of the matrices under multiplication. It is equivalent to the following local condition. For each edge $xy$ of color $c$ and distinct colors $a,b$ different from $c$, there are as many $z$ with colors $a,b$ on $xz,yz$ respectively as with colors $b,a$. In fact the two counts are entries of $A_a A_b$ and $A_b A_a$. At each fixed pair $x,y$, the table of counts by $a,b$ has row and column sums both $d-1$ at $c$ and both $d$ elsewhere. Symmetry away from row and column $c$ therefore implies symmetry everywhere. At $x=y$ this holds automatically.

## Reduction to five points

The [last palette reduction](../erdos-pyber-tuza-rainbow-six-cycle/LAST-PALETTE-ORBIT.md) implies that a sufficiently large counterexample, after permuting colors, has every rainbow triangle palette in

```math
\mathcal B=\{012,013,014,023,025,045,124,125,135,234\}.
```

We prove that this containment is impossible at **any** positive degree under the commutation hypothesis. We allow all triangles with a repeated color throughout.

Take independent infinite words whose coordinates are independent uniform vertices of the given finite coloring. Color two words by their edge at the first differing coordinate. The words are almost surely distinct. Looking at the first coordinate where three words are not all equal, a triangle either repeats a color or reads a triangle from the finite coloring. Thus the palette restriction holds. We need two conditional identities for an independent word $V$.

1. For a fixed word $X$, the color on $XV$ is uniform. At the first difference there are exactly $d$ choices of the other letter for each color.
2. For two fixed distinct words $X,Y$, the joint law of the colors on $XV,YV$ is invariant under swapping those two colors. Let $t$ be the first difference of $X,Y$ and let $x,y$ be their letters there. If $V$ leaves the common prefix earlier, the colors coincide. If it reaches $t$ and uses a third letter, the count table is symmetric by commutation. If it uses $x$ or $y$, one edge takes the color of $xy$ and the other has a uniform color from the tail. These last two cases have equal probability and switch the two edges.

The identities still hold conditional on four sampled root words, with $X,Y$ chosen among them and $V$ independent of those roots.

## Integer score

On five labeled points, omit one point $v$ and order the four remaining roots. Write $q$ for the root colors in edge order $01,02,12,03,13,23$, with indices referring to this order of the roots. The [integer table](commuting-weights.txt) defines two functions by word length. A seven-digit entry gives $L(q,a)$ and an eight-digit entry gives $P(q,a,b)$. Missing entries are zero after the following expansions.

* Permute the indices $0,1,2$ of the colors, using the same permutation on $3,4,5$ after adding three. This preserves the palette family.
* For $L$, permute the four roots fixing the first. For $P$, preserve the first two as a set, carrying the two final digits along with those roots.

For each $v$, add the following terms.

* For each single marked root, put it first and let $a$ be the color from it to $v$. Add $6L(q,a)-\sum_{c=0}^5 L(q,c)$.
* For each unordered pair of marked roots, put them first and let $a,b$ be their respective colors to $v$. Add $P(q,a,b)-P(q,b,a)$, keeping $q$ fixed in the subtraction.

The expansions make the ordering choices immaterial. Sum over all five choices of $v$, giving 20 single-root and 30 two-root terms. By the two conditional identities, each term has expectation zero.

The [checker](check_commuting.py) establishes that the total is nonnegative for every allowable five-point coloring. On the all-zero coloring it is $433969920$. This event has positive probability. Fix a color-zero edge $xy$ and prescribe five distinct length-three prefixes using only $x,y$. All first differences then have color zero. Thus the mean is strictly positive, a contradiction. This proves the theorem.

## Reproduction and scope

Use Python 3 without optimization to run [the checker](check_commuting.py) with the table next to it. No optimizer or external package is needed. The search for the weights used real-valued optimization followed by exact rational elimination on the zero-score equations and integer scaling. Only the resulting integers enter the proof.

The checker starts at one vertex and appends every possible star to one representative of each smaller orbit, rejecting each forbidden new triangle. This is exhaustive since a relabeling of the old vertices and colors extends to the new star. It marks the images under every vertex permutation and each of the six simultaneous color permutations. The same invariance, checked when expanding the table, makes one score per orbit sufficient.

| Vertices | Orbits | Labeled colorings |
| --- | ---: | ---: |
| 2 | 2 | 6 |
| 3 | 11 | 156 |
| 4 | 171 | 13,596 |
| 5 | 6,222 | 3,329,856 |

Of the 6,222 scores, 569 are zero and the least positive value is 36,702,576. The checker also verifies that none of the zero cases contains a triangle using exactly two colors from $0,1,2$ and no other color. The positive all-zero score alone suffices together with nonnegativity. The argument does not assert a uniform lower density of monochromatic five-point sets as the base order grows.

This is a computer-assisted partial result for [Erdős–Tuza, Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7), specifically the disjoint-triangles case recorded on [page 1 of Clemen and Wagner](https://arxiv.org/pdf/2303.15476#page=1). The [Cayley result](all-cayley.md) instead uses a regular group action and needs no commutation. See [issue #809](https://github.com/1337isnot1337/solved-conjectures/issues/809) for the eligibility search and the remaining unrestricted question. Cinna Davis and GPT-6.3 Astra, 12 December 2026. No independent review or Lean verification claimed.
