# A uniform red reserve gives linear blue buffer degrees at zero slack

**Status:** Structural partial for Bollobás–Eldridge–Catlin in the ordinary packing problem (no hard placement lists). Direct written audit only; no independent review, formal verification, priority claim, or unrestricted resolution.

Let $s+2\le L\le4s$, let $R$ and $B$ have order $Ls$, and let $\Delta(R)\le s$. Write $V(B)=U\sqcup W$, where $U$ has $L$ clusters of size $s-h$ and $W$ has size $N=Lh$. Assume the smooth core condition: each vertex has at most $\eta s$ neighbors in other clusters of $U$, and at most $k$ in any single other cluster, with $k\ge1$ fixed and $(e-1)\eta\le1/256$. Let $a$ be the maximum blue degree from $U$ to $W$, $b$ from $W$ to $U$, and $D=\Delta(B[W])$.

Put $p=\lceil10000k\log s\rceil$, and suppose
```math
100\sqrt{sp\log s}\le h\le s/4.
```
For all sufficiently large $s$, the graphs pack if
```math
sa+T\bigl((D-a)_++b+D\bigr)\lt Lh,
\qquad
T=\min\{s,\lceil h+10\sqrt{h\log s}\rceil\}.
```
In particular, one may take $a\le h/8$ and $b+2D\le3s/4$ for all sufficiently large $s$ in this range. Both $b$ and $D$ may be positive fractions of $s$, even when $h$ is of order $\sqrt{s}\log s$. For $L=s+2$ the actual red and blue degree caps may both equal $s$, at exact BEC equality. The preceding [frugal-buffer theorem](https://github.com/1337isnot1337/solved-conjectures/blob/548193b47fb05669cfb1eb2fce8cbdc0261ccc0d/research/bec-frugal-attached-blue-buffer.md) guarantees only $T=O(s/(\log s)^2)$ at its smallest width and uses a lower width of order $\sqrt{s}(\log s)^{3/2}$.

## Choose the reserve before coloring

Set $w=s-h$. Choose integers $q_i$ summing to $L$ and differing by at most one, so $s/(2p)\le q_i\le5s/p$ for large $s$. Uniformly partition the red vertices into $Z$ of size $Lh$ and groups $G_i$ of sizes $wq_i$. For any red vertex $v$, its neighbor count in $Z$ is hypergeometric with mean at most $h$. The exponential moment bound for sampling without replacement gives, at $h+B$ with $B=10\sqrt{h\log s}$, a tail of at most $\exp(-B^2/(2(h+B)))$. Since $h/\log s$ tends to infinity, this is at most $s^{-25}$. Thus there is room to impose the upper bound $T$ on red neighbors in $Z$ at every red vertex.

For each $v$ and $i$, the red neighbor count in $G_i$ is hypergeometric with mean
```math
\mu_i\le s\frac{wq_i}{Ls}\le (1-h/s)q_i.
```
The upper-tail bound at $q_i$ is at most $\exp(-(q_i-\mu_i)^2/(2q_i))$ (with probability zero when the mean is zero). Hence the failure probability is at most $\exp(-h^2/(4sp))\le s^{-2500}$. The sum of failure probabilities over all vertices and groups, and the reserve tests, tends to zero. These tests do not need the different group counts to be independent. Choose a partition satisfying all of them.

The maximum degree of $R[G_i]$ is at most $q_i-1$. Equitably color it with exactly $q_i$ colors by [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619), giving independent classes of size $w$ with no trimming. There are $L$ classes, and any red vertex has at most $5s/p$ neighbors in any class. This construction uses the reservoir to create slack in the induced groups while retaining the original global red maximum-degree bound.

## Core layout with logarithmically many groups

Use the layouts and endpoint counts of the [earlier core theorem](https://github.com/1337isnot1337/solved-conjectures/blob/592d72c8cd27e86cc048d18f64b3eeb1e642bd03/research/bec-separated-sublinear-blue-buffer.md#pack-the-clustered-core). The [weighted sampling bound](https://github.com/1337isnot1337/solved-conjectures/blob/1a768d00054bc3cf251bc7225f0c8ce83147790d/research/bec-mesoscopic-red-colors-smooth-blue-interfaces.md#a-weighted-sampling-bound) applies with coefficient bound $5/p$, weights in $[0,k]$, mean at most $\eta$, and threshold $1/128$. The failure probability in each endpoint test is at most $\exp(-p/(1280k))$, which is $O(s^{-7.8})$. There are $O(s^3)$ tests including the conditional red-slot bounds, so the same layout argument applies with $p$ proportional to $\log s$. The probability sums after conditioning on the layout are at most $(s/w)/128\le1/96$ at every endpoint. The previous canonical lopsided local lemma then packs the core.

## Finish by switching

Hold the core fixed and assign the red reserve vertices arbitrarily to $W$. For a pivot $z$ in $Z$ at blue slot $u$ in $W$, the two walk loads in the [deterministic gluing lemma](https://github.com/1337isnot1337/solved-conjectures/blob/548193b47fb05669cfb1eb2fce8cbdc0261ccc0d/research/bec-frugal-attached-blue-buffer.md#glue-by-the-deterministic-switch-rather-than-a-second-local-lemma) are at most $sa+T(D-a)_+$ and $T(b+D)$, respectively. The latter bound uses the uniform reserve degree control on **every** red vertex; it is not limited to red reserve vertices. With all $N$ partners initially allowed, the strict load condition provides a swap removing a collision at the buffer and creating none. Core-only collisions are already absent. Iteration finishes the packing. At the lower width the fact $T/h=1+o(1)$ yields the stated linear allowance for $b,D$.

The reservoir must still be given on the blue side, with directional attachment and smooth-core structure. The method does not imply the unrestricted conjecture. The [Lin–Yang](https://arxiv.org/abs/2612.05794v1) and [Kim–Liu](https://arxiv.org/abs/2612.10346v1) exact fixed-degree results and the fixed-slack asymptotic result do not imply this growing-degree, zero-slack regime. The earlier [Kun announcement qualification](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044) still applies.
