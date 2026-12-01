# Short differences as an obstruction to Rosen’s conjecture

Let $C_X(h)$ count **ordered** pairs of positive Rosen terms in $[X,2X)$ whose distance is at most $h$, including equal terms. Write $D(n)=R(n)-n$ with zero-pairs included in $R$. For $X\ge2$ and $1\le h\le X$ set

```math
 E_X=\left(\sum_{n\ge0}D(n)^2 e^{-n/X}\right)^{1/2}.
```

**Theorem.** With an absolute implied constant,

```math
 C_X(h)\ll h+\sqrt X+E_X/\sqrt h.
```

In particular, Rosen’s fourth-root estimate implies $C_X(\lfloor\sqrt X\rfloor)\le X^{1/2+o(1)}$. A fixed positive power in excess of $1/2$ at infinitely many scales would disprove the full conjecture. Equivalently as a sufficient test, if along infinitely many $X$ at most $X^{1/2-\eta}$ of the bins of width $\lfloor\sqrt X\rfloor$ in $[X,2X)$ contain a term, for some fixed $\eta>0$, the conjecture fails. Under the conjecture [Theorem B](PROOF.md) gives $\asymp\sqrt X$ terms in that interval. Cauchy–Schwarz on the bin populations forces at least a constant times $X^{1/2+\eta}$ pairs in that case.

## Localizing a Fourier estimate to the interval

Use $s=1/X$, $z_v=e^{-v+it}$, $s\le v\le2s$. Let $F$ include zero and put $M(z)=\sqrt2(1-z)^{-1/2}$ with the branch positive at zero. The [representation identity](PROOF.md) gives

```math
 F(z_v)^2-M(z_v)^2=2(1-z_v)g(z_v)-F(z_v^2),\qquad
 g(z)=\sum_{n\ge0}D(n)z^n.
```

For $|t|\le1$ write $u=s+|t|$ and $J(t)=\sup_{s\le v\le2s}|g(z_v)|$. Then $|1-z_v|\asymp u$, while the unconditional global counting bound gives $|F(z_v^2)|\ll\sqrt X$. Parseval, followed by integration of the radial derivative, yields

```math
 \|J\|_{L^2(-\pi,\pi)}\le\|g(z_s)\|_2+
 \int_s^{2s}\|\partial_v g(z_v)\|_2\,dv\ll E_X.
```

Indeed $n^2 e^{-2vn}\ll s^{-2}e^{-sn}$ uniformly in that integral. Define $H(t)=F(z_s)-F(z_{2s})$. Its coefficient weights $e^{-a/X}-e^{-2a/X}$ are nonnegative for all selected terms and bounded below by an absolute positive constant on $[X,2X)$.

We claim

```math
 |H(t)|^2\ll s^2 u^{-3}+\sqrt X+u J(t).
```

Let $B=\sup_v |F(z_v)^2-M(z_v)^2|$, which is $O(\sqrt X+uJ(t))$. If $B\ge c/u$ for a sufficiently small absolute $c>0$, then $|M(z_v)|^2\ll B$ and hence $|F(z_v)|^2\ll B$ at both endpoints. Otherwise, since $|M(z_v)|^2\asymp1/u$, the squared ratio $F(z_v)^2/M(z_v)^2$ stays within $1/2$ of one. The unsquared ratio has real part of constant sign along the radial segment. For that sign $`\epsilon\in\{-1,1\}`$, factor the difference of squares to get $|F(z_v)-\epsilon M(z_v)|\le B/|M(z_v)|\ll\sqrt B$. Also $|M(z_s)-M(z_{2s})|\ll s u^{-3/2}$ by integration of its derivative. This proves the claim without making any assumption on the sign from one frequency to another.

Multiply $|H(t)|^2$ by $(1-h|t|)_+$ and integrate. The integral of this kernel times $e^{idt}$ is $h^{-1}(\sin(d/(2h))/(d/(2h)))^2$, including its continuous value at zero. It is nonnegative at every difference and $\gg1/h$ for $|d|\le h$. All weights in $H$ are nonnegative, so

```math
 C_X(h)\ll h\int_{-1/h}^{1/h}|H(t)|^2\,dt.
```

The integral of $s^2u^{-3}$ is bounded absolutely. Since $h\le X$, Cauchy–Schwarz gives $`\int_{-1/h}^{1/h}u J(t)\,dt\ll h^{-3/2}E_X`$. The theorem follows. If $D(n)\ll_\varepsilon (1+n)^{1/4+\varepsilon}$ for every $\varepsilon>0$, then $E_X\ll_\varepsilon X^{3/4+\varepsilon}$, giving the claimed consequence.

## What the released terms show

The [exact counter](src/short_pairs.py) verifies the compressed SHA-256 from cubres’s release and makes one pass through its CSV. The bins start at $X$. Both endpoints of the distance inequality are allowed, and the right endpoint of the dyadic interval is excluded. These counts test the obstruction at finite scales. Their growth does not establish a power law. [Data release](https://github.com/cubres/erdos-954-computations/releases/tag/v1.2.0)

| $X$ | $h$ | Terms | Ordered close pairs | Occupied bins |
| ---: | ---: | ---: | ---: | ---: |
| $10^6$ | 1,000 | 661 | 5,551 | 111 |
| $10^8$ | 10,000 | 6,598 | 215,868 | 315 |
| $10^{10}$ | 100,000 | 66,160 | 9,529,824 | 972 |
| $10^{12}$ | 1,000,000 | 663,429 | 320,403,627 | 3,196 |
| $10^{13}$ | 3,162,277 | 2,090,427 | 1,468,060,505 | 7,625 |

At the last scale a term has on average more than 702 neighbors at distance at most $h$ when the term itself is counted. This criterion can detect clustering spread over thousands of bins. To conclude a disproof one must force sufficiently strong clustering at unbounded scales using the greedy rule.
