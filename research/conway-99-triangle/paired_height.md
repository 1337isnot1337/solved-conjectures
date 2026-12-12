# Negative fields supported on two incident exteriors

[Conway problem, #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Overlapping exteriors](OVERLAP.md) · [Sources](overlap_sources.md)

**Partial result, 12 December 2026.** Let $A$ be the adjacency of a hypothetical strongly regular graph with parameters $`(99,14,1,2)`$. Let $W$ be the 40 vertices anticomplete to two triangles meeting at $o$. If $`f\ne0`$ is any integral eigenvector of eigenvalue $-4$ supported in $W$, its positive mass is at least thirteen and its squared norm at least 26. At either mass thirteen or fourteen the vector is signed-unit, its two sign sets are independent, and it induces a four-regular bipartite graph on its support.

This concerns the **negative** eigenspace. Singularity of the [paired shift at three](OVERLAP.md#two-exteriors-and-their-shared-determinant) is a different question. The argument uses no symmetry, lattice minimum or rank choice.

Yongxian Zhang studied the exterior heights of [norm sixteen](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/n16-zero-star-forest.md), [norm eighteen](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/shared-norm-18/n18-zero-stars-switches.md) and [norm twenty](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/n20-exterior-heights.md) fields. We count the heights separately in the two-triangle partition and allow arbitrary integer entries from the start.

## Counting pairs of contacts

The neighborhood of $o$ is a matching. Write $O$ for the ten ordinary anchors outside the two selected edges. Each outer site has exactly two anchors on distinct edges and each such pair occurs once. Besides $W$, whose labels use only $O$, we have $X$ of size 40 with one selected anchor and $C$ of size four with two. For $`w\in W`$ let $c_w$ count its neighbors in $C$. Its four nonadjacent selected anchors each have two common neighbors with it. Thus $w$ has $8-2c_w$ neighbors in $X$ and $4+c_w$ in $W$.

Write $`f=p-q`$ with disjoint nonnegative parts of common mass $m$, squared norms $u,v$, and supports $P,Q$. On the complement of $`P\cup Q`$ put $`h=Ap=Aq`$, extending $h$ by zero on the support. Then

```math
\sum_O h=2m,\qquad \sum_X h+2\sum_C h=8m.
```

Let $`B=\sum_i\binom{h_i}{2}`$. On the one hand $`A^2=12I-A+2J`$ gives

```math
\sum_i\binom{(Ap)_i}{2}
=m^2+6u-7m-\tfrac12p^TAp .
```

The terms on $Q$ have $`Ap=4q+Aq`$, so contribute at least $`8v-2m+4q^TAq`$. We may also exchange signs. Taking the stronger of the two estimates after dropping the edge terms gives

```math
B\le m^2-5m-u-v-7|u-v|\le m(m-7).
```

For $u=v$, the identity $`p^TAq=p^TAp+4u=q^TAq+4v`$ gives $`e=p^TAp/2=q^TAq/2`$, a nonnegative integer. We can then retain the edge terms and obtain

```math
B\le m^2-5m-2u-9e .
```

On the other hand $`\binom{h}{2}\ge kh-\binom{k+1}{2}`$ for all integers, with equality just at $k,k+1$. On $O,X,C$ use the respective triples of slopes $`(1,1,2),(2,1,2),(2,2,4)`$. This gives

```math
B\ge\max(10m-62,\ 12m-82,\ 20m-190).
```

Nonnegativity first forces $`m\ge7`$. The first lower bound excludes seven through eleven and the second excludes twelve. This proves the mass and norm bounds.

## Equality and the next mass

At $`m=13,14`$ the bounds give $`74\le B\le78`$ and $`90\le B\le98`$, respectively. The squared norms are both congruent to $m$ modulo two. Hence $`u=v`$ and $`e=0`$. The excess $u-m$ is zero or two at thirteen, and zero, two or four at fourteen.

Excess two on each side means one double per side. A double needs opposite mass eight, hence at least seven neighbors in $W$ and three in $C$. If the doubles are adjacent they share at least two neighbors in $C$, impossible. Otherwise each needs eight neighbors in $W$ and they share all four in $C$, again impossible.

In the last case $`m=14,\ u=v=18`$, each side has two doubles and ten units. Equality holds at the lower bound 90. The heights on $O,X,C$ lie respectively in $`\{2,3\},\{2,3\},\{4,5\}`$, and all unused sites in $W$ have height at most one. Write $`r=\sum_C h`$. Summing $Ap$ on $W$ gives $4m+r$, of which $4m$ comes from the support. There are sixteen unused sites, so $`16\le r\le16`$. All corners have height four and all $X$ sites have height two. Only two anchors have height two.

For $`s=p+q`$, independence on each side gives $`As=4s+2h`$, whence

```math
Ah=2m\mathbf1-4s-5h.
```

At any double the neighbor heights thus sum to twenty. Its $C$ and $X$ neighbors contribute $`4c_w+2(8-2c_w)=16`$, so both anchors must have height two. All the doubles would have the very same label, impossible. Thus the excess is zero. The eigenvector equation now gives exactly four opposite neighbors per support site.

These bounds allow mass thirteen. They give no assertion of a matching example or existence of any nonzero field on $W$.
