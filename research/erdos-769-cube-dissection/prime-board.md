# Unit cubes forced in an integral dissection of a prime-sided cube

Let $P$ be prime and $d\ge\pi(P)-1$. In any proper dissection of a cube of side $P$ into integer-sided cubes, let $U$ count the unit cubes. For every prime $q<P$, write $r_q$ for the distance from $P$ to the nearest multiple of $q$. Then

```math
 U\ge P^d\prod_{q\lt P,\ q\ {\rm prime}}\frac{r_q}{P}
 \ge P^d\exp\big(-O(P\log\log P/\log P)\big).
```

In particular, at $d=p-1$ and $P=p$ the minimum possible number of **unit cubes alone**, taken over all such proper integral dissections, satisfies

```math
 \lim_{p\to\infty,\ p\ {\rm prime}}
 \frac{(\min U)^{1/(p-1)}}{p}=1.
```

The upper bound uses the unit grid. This excludes saving any fixed exponential factor by merging a regular $p$-grid into integer-sided cubes. Every such merged grid yields a count zero modulo $p$ by Fermat's theorem. The root asymptotic permits a subexponential saving, including the factor of order $p$ that could matter in building all residues.

## A signed weight on the cells

Assign one coordinate to each prime $q<P$. Faces are at integer coordinates, as seen by following a generic coordinate line from the boundary to any tile. In the coordinate for $q$, give the integer cells a periodic real weight of period $q$, zero sum over a full period, and absolute value at most one. If $u=P\bmod q$, give the first $u$ positions weight $r_q/u$ and the remaining $q-u$ positions weight $-r_q/(q-u)$. The sum over the full side $P$ equals $r_q$. Unassigned coordinates have weight one.

Give a unit cell the product of its coordinate weights. Each tile of side at least two has a prime factor $q<P$. Its sum vanishes because its interval in coordinate $q$ consists of full periods. A unit tile contributes at most one. The sum over the parent factors as stated, proving the finite bound. This uses the usual product coloring for brick tilings with a bounded weight chosen to maximize each surviving interval sum. [Bower–Michael on brick tilings](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v11i1n7)

## Size of the product

Write $R=\log P$. Each logarithmic loss $\log(P/r_q)$ is at most $R$. There are at most $P/R^2$ primes $q\le P/R^2$. Among the remaining primes, count those with $r_q<P/R^4$. Each lies in an interval

```math
 \left|q-\frac Pj\right|<\frac{P}{jR^4},
 \qquad 1\le j\le R^2+1.
```

Counting even all integers in these intervals gives $O(P\log R/R^4+R^2)=O(P/R^2)$ exceptional primes. Together the two exceptional sets cost $O(P/R)$. Every other prime costs at most $4\log R$, and the elementary Chebyshev bound gives $O(P/R)$ primes in total. This proves the stated loss estimate.

As another consequence, if the dimension is $d=p-1$, then for fixed $C>1+\epsilon>1$ and all sufficiently large $p$, an integral proper dissection on **any prime board side** $(1+\epsilon)p\le P\le Cp$ already requires more than $d^d$ tiles. Indeed $d\ge\pi(P)-1$ in this range and the logarithmic loss is $o(d)$ uniformly.

## Scope and related results

A general tiling has rational side lengths. Its primitive integral scaling need not have a prime outer side. The argument also loses the contribution of the parent if a selected period divides its side. It therefore cannot be applied to all first occurrences of tile-count residues. Results on prime integer cube dissections at fixed dimension and fixed-dimensional estimates for tiling boxes have a different order of quantifiers here. [Higher-dimensional prime tiling](https://arxiv.org/abs/2201.11545) · [Walters](https://doi.org/10.1016/j.disc.2008.07.028)
