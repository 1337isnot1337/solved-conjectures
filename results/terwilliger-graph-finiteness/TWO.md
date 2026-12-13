# Two choices toward the other endpoint

**Theorem.** For every $`s\ge2`$ and every $`k`$, the diameters of connected $`(s,2,3,k)`$-graphs are bounded for fixed parameters. The same is true for $`(2,2,4,k)`$-graphs. In particular these graphs are finite.

See the [definitions and harmonic function lemmas](HARMONIC.md). [Chen, Theorem 1.11](https://arxiv.org/pdf/2610.36620v2#page=6) gives the first assertion under $`k\ge10^8`$. The proof below removes the degree hypothesis. The terminal incidence method and cubic comparison build on [Section 5.5 of that paper](https://arxiv.org/pdf/2610.36620v2#page=52). We use harmonicity to impose the averaging equations exactly. Keeping the last path increment in the energy estimate then permits a square completion at every degree. These are partial results for Terwilliger’s conjecture.

## 1. All scales from three onward

Suppose $`s\ge3`$, $`c=2`$, $`a=3`$ and that diameters are unbounded. Use the [limit lemma and notation](HARMONIC.md) at the root of maximum energy one. Write $`T=E_1z`$, $`\xi=z-T`$ and $`B=I-E_{\ell-1}`$. Equations (1) and (4) there give

```math
 \begin{aligned}
 T&=b_\ell D_1,\qquad \|T\|^2=b_\ell^2,\qquad
 \langle T,\delta\rangle=b_\ell r^{1-\ell},
 \\ RT&=[(r-1)I+F-F^2]T,\qquad
 BFT=FT-eT,\qquad e=-3/r.
 \end{aligned}                                               \qquad (1)
```

In particular $`\langle T,FT\rangle=e\|T\|^2`$. The bound on the energy gives an upper bound on the sum of squared function values in the last sphere. Indeed at each leaf of $`Z`$ the squared increments over all $`k`$ neighbors sum to at most $`k`$. The mean of the neighboring values is the value there. Removing the parent term $`\|z-\delta\|^2`$ and the horizontal terms $`3\|z\|^2`$ gives

```math
 2\|v\|^2\le(r-3)\|z\|^2+2\langle z,\delta\rangle+k-\|\delta\|^2.
                                                                  \qquad (2)
```

For a lower bound put $`w=Pv=rz+\delta-Fz`$ and $`L=3I-F`$. Expand about $`P^\top T`$ and use $`\|P\|^2\le2(r-3)`$ to obtain

```math
 \begin{aligned}
 2\|v\|^2
 &\ge4\langle T,w\rangle-2\langle T,RT\rangle
        +\frac{\|w-RT\|^2}{r-3},
 \\ w-RT&=(r-3)\xi+\delta+L\xi+(I-F)^2T.
 \end{aligned}                                               \qquad (3)
```

Keep the squared first term and its cross terms in the last norm, dropping only the square of the remainder. Also $`\|\delta\|^2\ge\|B\xi\|^2`$, since the parent function and $`T`$ are killed by $`B`$. Subtracting the upper bound (2) from the lower bound (3) now gives

```math
 \begin{aligned}
 0&\ge r\|T\|^2-k+2\langle T,\delta\rangle+\mathcal Q,
 \\ \mathcal Q&=(5-6e)\|T\|^2+2\|FT\|^2+\|B\xi\|^2
       +2\langle\xi,L\xi\rangle+2\langle\xi,(F^2-4F)T\rangle.
 \end{aligned}                                               \qquad (4)
```

For example, the terms with $`\delta`$ in (3) have coefficients $`4T+2\xi`$, leaving $`2T`$ after subtraction. The contribution of $`-4\langle T,F\xi\rangle`$ adds to $`2\langle\xi,(I-F)^2T\rangle`$, giving the last term in (4) by orthogonality.

Set $`\phi=FT-eT`$ and $`\eta=\xi-\phi/2`$. We have $`B\phi=\phi`$ and $`\eta\perp T`$. Direct expansion yields

```math
 \begin{aligned}
 \mathcal Q
 &=\|B\eta\|^2+2\langle\eta,L\eta\rangle
       -(1-2e)\langle\eta,\phi\rangle
 \\ &\quad+\left(5-6e+\frac94 e^2-\frac12 e^3\right)\|T\|^2
       +\frac12\langle T,F^3T\rangle-\frac14\langle T,F^2T\rangle.
 \end{aligned}
```

Here $`L`$ is positive semidefinite. Since $`\langle\eta,\phi\rangle=-\langle\eta,LT\rangle`$, the first line is at least $`-(1-2e)^2(3-e)\|T\|^2/8`$. For the last two terms use

```math
 \frac12(x+3)(x-7/4)^2
 =\frac{x^3}2-\frac{x^2}4-\frac{119}{32}x+\frac{147}{32}
 \ge0\qquad(-3\le x\le3).
```

The spectrum of $`F`$ lies in this interval. Substitution gives

```math
 \mathcal Q\ge\frac{1-21e+8e^2}{32}\|T\|^2\gt0.
```

But $`r b_\ell^2\ge r(1+1/r)^2\gt k`$ and $`\langle T,\delta\rangle\gt0`$, contradicting (4).

## 2. Scale two and the equality case

At $`s=2`$, finiteness for $`a=3`$ is already known from the curvature formula, as noted by [Chen, p. 52](https://arxiv.org/pdf/2610.36620v2#page=52). At $`a=4`$ the lower bound obtained by optimizing the quadratic in the local eigenvalue is zero. We treat the equality case.

Suppose $`a=4`$ and use the limit lemma. At any vertex $`x`$ subtract $`f(x)`$, write $`h`$ for the neighbor values and $`y`$ for values at distance two. Let $`H`$ be adjacency on the neighbors, $`P`$ their incidence to the second sphere and $`J`$ the all-ones matrix. Use ordinary counting norms in this section. Harmonicity and the two common-neighbor counts give

```math
 Py=(kI-H)h,\qquad
 PP^\top=(k-2)I+J+(a-2)H-H^2 .
```

For two distinct neighbors, the common neighbors are the root, the ones in the first sphere and the ones counted in the Gram matrix. On the diagonal the row size is $`k-1-a`$. Expanding squares and using $`\sum h_i=0`$ gives

```math
 \begin{aligned}
 k\sum_{u\sim x}(E_f(u)-E_f(x))
 &=2\|y\|^2+(a-2k)\|h\|^2
 \\ &=2\|y-P^\top h\|^2+2\|(H-2I)h\|^2
 \end{aligned}
```

at $`a=4`$. At a vertex of maximum energy both squares vanish and all neighbors also maximize the energy. Hence equality holds throughout. In particular, whenever $`p,q`$ are nonadjacent with common neighbors $`x,u`$,

```math
 f(p)+f(q)=f(x)+f(u).                                      \qquad (5)
```

For any edge $`xu`$ its four common neighbors induce a disjoint union of cliques. An induced path on three of them would give the endpoints three common neighbors. If this union is a single clique, the edge belongs to a clique of order six. The other five vertices of this clique form an entire component of the link at $`x`$, since the link has degree four. The adjacency matrix there has eigenvalues four and minus one. Thus $`Hh=2h`$ makes $`h`$ vanish on that component.

If the union has multiple parts, (5) implies that $`f`$ is constant on each part by comparison with a vertex in another part. It follows that $`f`$ is constant on every clique of order four. Indeed, for any pair in it, use the edge through the complementary pair. The first pair belongs to one part of its common neighborhood, and in the single-part case the entire clique is constant by the preceding paragraph.

If an edge still has unequal endpoint values, all its common-neighbor parts must be singletons. Then (5) forces all four common neighbors to have the midpoint value. Take one of them. The edge from it to the lower endpoint again has unequal values, so its common neighbors must have the new midpoint value. The original upper endpoint is one of these neighbors, a contradiction.

[Bounds for general counts and scales](SCALES.md) · [Checks and sources](REVIEW.md) · [Issue](https://github.com/1337isnot1337/solved-conjectures/issues/1666)
