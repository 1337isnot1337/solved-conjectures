# Keeping the diagonal correction in the split count

Partial result for [#1827](https://github.com/1337isnot1337/solved-conjectures/issues/1827), the [balanced six-color problem](README.md). Suppose $n=6d+1$, each color has degree $d>0$ at each vertex, and there is no rainbow $`K_{2,3}`$. The following strengthen the [symmetry bounds](SYMMETRY.md) and [four-neighborhood count](FOUR-TWINS.md).

- Let $m$ be the largest class size over all ten binary splits of the colors into two triples. Then $m\ge\max((n+29)/60,(n-31)/40)$, so some split has a class this large.
- For every color-preserving group the gcd of the vertex orbit sizes is at most **43**. With vertex transitivity allowing color permutations, $n\le205$.
- For $d\ge300$ at least $n^2/750$ ordered pairs of distinct vertices agree in at least four color neighborhoods outside the pair. Some fixed four colors admit a common class of size at least $1+n/2800$.

## A corrected pair matrix

Use the [pair matrix and notation](FOUR-TWINS.md#the-matrix-of-a-pair) $B,h,k$. Thus $h$ is the trace of $B$ and $k$ counts splits for which the two vertices lie in the same class. Take expectation over all ordered pairs, including the diagonal. For distinct vertices add $1/d$ to the diagonal entry of $B$ indexed by their edge color, as in [the symmetry argument](SYMMETRY.md#a-large-class-in-a-single-split). Leave equal pairs alone. Write $C$ for the resulting doubly stochastic matrix and $H$ for its trace. Then

```math
0\le H\le6,\qquad EH=1+5/n,\qquad E H^2\ge E\|C\|_F^2\ge2+4/n.
```

Indeed $Eh=6d/n$ and the [four-cycle identity](FOUR-TWINS.md#the-matrix-of-a-pair) gives $`E h^2=E\|B\|_F^2`$. The correction increases the squared trace by at least the increase in the squared Frobenius norm, since the trace contains the corrected entry and all entries are nonnegative.

On the diagonal $C=I$. For distinct pairs the [Tutte cases](SYMMETRY.md#a-large-class-in-a-single-split) give squared norm at least two except for one estimate that we refine here. Suppose deleting one color leaves two isolated colors. Symmetrize $C$ by averaging with its transpose, which cannot increase the norm. Each isolated color has a diagonal entry $1-t$ and mass $t$ to the deleted color. Its diagonal and the two symmetric entries contribute $(1-t)^2+2t^2\ge2/3$. Among the three other surviving colors let $u$ be their total mass to the deleted color. Their internal block and their entries to and from that color contribute at least $(3-u)^2/9+2u^2/3\ge6/7$. The disjoint contributions suffice since $4/3+6/7>2$.

For a class of size $s$ in one split the [class calculation](FOUR-TWINS.md#counting-all-splits) gives a sum of $h$ of at least $2s^2-(s^2-s)/(3d)$. The correction adds $(s^2-s)/d$. Summing gives $E[k(H-2)]\ge0$. Also $H\ge1$ whenever $k=0$.

## Class sizes and orbits

Over distinct pairs the mean of $H$ is exactly one. Write $`E_*`$ for this conditional mean. Removing the diagonal gives $`E_* (H-1)^2\ge1-30/(n-1)`$. Since $0\le H\le6$, the variance is at most $`6E_*(1-H)_+`$, by bounding the two squared deviations separately and using equality of their first moments. A deficit requires a shared split. Each vertex has at most $10(m-1)$ such partners. Hence $n-31\le60(m-1)$.

For the other bound use $(6-H)(H-1+k)\ge0$ pointwise. Consequently

```math
2+4/n\le E H^2\le 7EH-6+E[k(6-H)]\le 1+35/n+4Ek.
```

Each split contributes at most $m/n$ to $Ek$, including equal pairs. Thus $40m\ge n-31$.

Let $g$ be the orbit gcd of a color-preserving group and $r=n/g$. By the [orbit divisibility proof](SYMMETRY.md#class-sizes-and-orbits), $m\le r$. Thus $(g-40)r\le31$ and $(60-g)r\ge29$. If $g\ge44$, then $2\le r\le7$ and $gr\equiv1\bmod6$, so $r=5$ or $7$. For $r=5$ this would require $44\le g\le46$ and $g\equiv5\bmod6$. For $r=7$ it forces $g=44$. Both are impossible.

For a transitive group permuting colors, take the kernel of the color action. Its orbits have equal size $g$ and their number $r$ divides both $n$ and $720$, so $r=1$ or $5$. If $r=5$ then $g\equiv5\bmod6$, hence $g\le41$. This gives $n\le205$ in either case.

## Four colors in common

Use the [split classification and weight](FOUR-TWINS.md#how-much-overlap-is-necessary) $L=0,1,4$ for $k\le2$, $k=4$, $k=10$ respectively. With $H$ the same pointwise inequality has **no error term**.

```math
 H^2\le31H-30-15k(H-2)+120L.
```

For $k=0,1,2$ the differences are $(H-1)(30-H)$, $H(16-H)$ and $(6-H)(H+5)$. For larger $k$ the extra cost is at most $60(k-2)=120L$. Taking expectations yields $120EL\ge1-151/n$. Equal pairs contribute $4/n$ to $EL$. Thus the off-diagonal weight divided by $n^2$ is at least $(1-631/n)/120$.

Each pair has weight at most four. Each positive-weight pair contributes at least its weight in incidences with four-color choices, since a pair of weight four agrees in all six colors. The [equivalence-class count](FOUR-TWINS.md#how-much-overlap-is-necessary) therefore gives at least $n^2(1-631/n)/480$ distinct-vertex ordered pairs and a class of size at least $1+n(1-631/n)/1800$. For $n\ge1801$ these imply the stated bounds.

This written argument leaves the asymmetric problem open. No formal verification is claimed.
