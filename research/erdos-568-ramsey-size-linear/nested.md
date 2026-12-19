# A clique test for Ramsey size linearity across all degree scales

**Partial answer to [Erdős 568](https://www.erdosproblems.com/568).** Let $G$ be a fixed graph. If $`R(G,K_t)=O_G(t^{5/4})`$, then $G$ is Ramsey size linear. This means that for **every** graph $H$ with $`m\ge1`$ edges and no isolated vertices we have $`R(G,H)=O_G(m)`$. No restriction is placed on the degrees of $H$.

In fact it suffices that, for all sufficiently large $t$,

```math
R(G,K_t)\le A\,t^{5/4}
\exp\left(\frac{(\log 2)^2}{16}\frac{\log t}{(\log\log t)^2}\right).
```

All logarithms are natural. The [1993 problem of Erdős, Faudree, Rousseau and Schelp](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyLinearTree.html) asks for this conclusion under the **quadratic** bound. The [tree premise](PROOF.md#proposition-1-the-tree-hypothesis-is-automatic) is automatic. The quadratic case remains open.

## What the proof needs

A [previous argument](containers.md#remaining-gap) has to balance the host space required by a dense part of the target against the space required by its many lower-degree vertices. [Daniil Demin's 11 December 2026 manuscript](https://doi.org/10.5281/zenodo.25081176), in the proof for growing degeneracy, uses a Kleitman–Winston container argument to obtain a single set with small relative maximum degree in red. We give a self-contained version with slack in the logarithms. We then **nest** such sets at chosen degree thresholds. In the embedding order all earlier neighbors of a vertex already lie in the set needed for that vertex.

We work directly with a finite red graph $F$. All pairs of distinct vertices missing from $F$ are blue. The only hypothesis used is that, for each positive integer $t$, every set with at least $`tB(t)`$ vertices contains a red-independent set of size $t$. We take

```math
B(t)=C\,z^{1/4}\exp\left(\lambda\frac{\log z}{(\log\log z)^2}\right),
\qquad z=\max(t,10^4),\qquad \lambda=\frac{(\log 2)^2}{16},
```

where $`C\ge1`$ is fixed. This function is nondecreasing, since $`u/(\log u)^2`$ is increasing for $`u\ge\exp(2)`$. For a red graph with no $G$, the stated Ramsey hypothesis gives this property upon increasing $C$ for finitely many $t$. Every induced subgraph inherits the property with the same $B$.

## 1. One restriction

Let $d$ be a sufficiently large integer in terms of $C$ and put

```math
k=\left\lceil d(\log d)^3\right\rceil,\qquad B=B(k).
```

Every nonempty $N$-vertex red graph with the property above has a subset $U$ such that

```math
|U|\ge \frac{N}{32 B},\qquad \Delta(F[U])\lt \frac{|U|}{2d}.
\tag{1}
```

If $`N\lt\lceil kB\rceil`$, take an independent set of size $`\lfloor N/B\rfloor`$ when that number is positive, or a singleton otherwise. This works by monotonicity since $`N\lt kB`$.

Suppose $`N\ge M=\lceil kB\rceil`$. By counting the $M$-sets containing each independent $k$-set, the number of independent $k$-sets is at least

```math
\frac{\binom Nk}{\binom Mk}\ge (N/M)^k .
```

Assume (1) fails. Fix an order for breaking ties and start with the whole vertex set. For an independent $k$-set $I$, query a maximum-degree vertex of the current red graph until at most $`N/(32B)`$ vertices remain. If the queried vertex lies outside $I$, discard it. Otherwise record it and discard it and its current neighbors. The latter operation reduces the current size by a factor at most $`1-1/(2d)`$. Therefore the recorded set has size at most

```math
f=\lceil 2d\log(32 B)\rceil+1.
```

The set of recorded vertices determines the final remaining set. Replay the deterministic queries, testing membership in the recorded set. No unrecorded member of $I$ was discarded, by independence.

For large $d$, $`f=O_C(d\log d)\le k/2`$. The upper count of independent $k$-sets is at most

```math
\begin{aligned}
\sum_{i=0}^{f}\binom Ni
\binom{\lfloor N/(32B)\rfloor}{k-i}
&\le\sum_{i=0}^{f}N^i
\left(\frac{2\mathrm e N}{32 B k}\right)^{k-i}.
\end{aligned}
```

Divide by $(N/M)^k$. Since $`M\le2Bk`$, the ratio is at most

```math
(f+1)M^f(\mathrm e/8)^{k-f}=o(1),
```

as $`f\log M=O_C(d(\log d)^2)=o(k)`$. This contradiction proves (1).

## 2. The choice of scales

For positive integers $j$ set

```math
b_j=2^j\sqrt j,\qquad d_j=\lfloor\exp(b_{j+1})\rfloor,\qquad
k_j=\lceil d_j(\log d_j)^3\rceil .
```

For every sufficiently large $j$,

```math
\log(32 B(k_j))\le b_j-b_{j-1}.
\tag{2}
```

To check the available margin, apply the centered second difference to the function $`x\mapsto\sqrt{x}`$. Its negative second derivative is $`1/(4x^{3/2})`$. Integrating this against the triangular weight $`1-|x-j|`$ on $`[j-1,j+1]`$, of integral one, gives

```math
\begin{aligned}
b_j-b_{j-1}-b_{j+1}/4
&=2^{j-1}(2\sqrt j-\sqrt{j-1}-\sqrt{j+1})
\\ &\ge \frac{b_{j+1}}{16(j+1)^2}.
\end{aligned}
```

Write $`u=b_{j+1}`$ and $`a=(j+1)\log 2`$. We have $`\log k_j=u+O(j)`$ and $`\log\log k_j\ge\log u=a+\tfrac12\log(j+1)`$ for large $j$. Hence

```math
\log(32B(k_j))\le
\frac u4+\frac{\lambda u}{(a+\tfrac12\log(j+1))^2}+O_C(j).
```

The second-difference margin above is at least $`\lambda u/a^2`$. Subtracting the middle term in the last display leaves a margin of order $`u\log(j+1)/(j+1)^3`$, which dominates the additive $`O_C(j)`$. This proves (2).

## 3. Simultaneous embedding

Fix $`j_0\ge2`$ large enough for (1) and (2) to hold at every scale $`j\ge j_0`$. Take

```math
N\ge 8m\exp(b_{j_0}-b_{j_0-1}).
```

Start with $`U_{j_0-1}=V(F)`$. For $`j=j_0,j_0+1,\ldots`$, apply (1) inside $`U_{j-1}`$ with $d=d_j$ to obtain $`U_j\subseteq U_{j-1}`$. Stop once $`d_j\ge\Delta(H)`$. By (2) the size losses telescope, so

```math
|U_j|\ge N\exp(b_{j_0-1}-b_j),\qquad
\Delta(F[U_j])\lt |U_j|/(2d_j).
```

Embed the vertices of $H$ in nonincreasing order of degree. For a vertex $v$ take the first $`j\ge j_0`$ with $`\deg_H(v)\le d_j`$. Embed it in $U_j$. The previous images all lie in $U_j$ by nesting and the degree order.

At $j=j_0$ there are at most $2m$ vertices to embed in total and $`|U_{j_0}|\ge8m`$. For $`j\gt j_0`$, the degree of $v$ and each earlier vertex is at least $`d_{j-1}+1\gt\exp(b_j)`$. By summing degrees, these vertices together number less than

```math
2m\exp(-b_j)\le |U_j|/4.
```

Thus at most a quarter of the current set has been used. The red neighborhoods of the at most $d_j$ earlier neighbors of $v$ exclude less than half the set. There is an unused vertex joined in blue to all their images. This completes the embedding and proves the theorem.

## Why these particular bounds stop short of the quadratic test

Consider the sufficient size calculation alone. Suppose a restriction at degree $d_j$ is charged a factor $`d_j^\rho`$, without even charging logarithms. To guarantee room for order $`m/d_{j-1}`$ earlier images by multiplying all these losses, one would need, for some constant $K$ and unbounded increasing thresholds,

```math
\rho\sum_{i=1}^j x_i\le x_{j-1}+K,
\qquad x_i=\log d_i.
```

This is impossible for $`\rho\gt1/4`$. Indeed put $`S_j=\sum_{i=1}^j x_i`$. With $`1/4\lt\rho'\lt\rho`$, absorb $K$ into $`(\rho-\rho')S_j`$ for large $j$. Then $`\rho' S_j\le S_{j-1}-S_{j-2}`$. For $`a_j=S_{j-1}/S_j`$ this says

```math
a_j\ge \frac{\rho'}{1-a_{j-1}}.
```

As long as $`0\le a_{j-1}\lt1`$, the right side exceeds $`a_{j-1}`$ by at least $`\rho'-1/4`$, a contradiction after finitely many steps. This limits the accounting by separate worst-case losses. It gives no obstruction to the conjecture itself.

## Attribution and verification

This continues [issue 1148](https://github.com/1337isnot1337/solved-conjectures/issues/1148). The [source and venue screen](https://github.com/1337isnot1337/solved-conjectures/issues/1148#issuecomment-7651643590) included the work of Draganić and Sudakov, Demin, the [earlier reductions](PROOF.md) and the [ordered-clique argument](containers.md). The one-restriction proof follows the container and independent-set counting method. The scale sequence, its compatibility across all target degrees and the bound on this use of the method are the additional arguments here.

OpenAI Codex under the direction of Cinna Davis, 12 December 2026. Written proof checked by its author. No independent review, external refereeing or Lean verification.
