# Global average attachment to the blue buffer

**Status:** Structural partial for ordinary Bollobás–Eldridge–Catlin packing. Direct written audit only; no independent review, formal verification, priority claim, or unrestricted resolution.

As in the [uniform-red-reserve theorem](UNIFORM-RED-RESERVE.md), take $s+2\le L\le4s$, red and blue graphs of order $Ls$, and red degree cap $s$. Let blue have a core $U$ of $L$ clusters of size $s-h$ and a buffer $W$ of size $N=Lh$. In the core, let the external maximum degree be at most $\eta s$ and the maximum number of neighbors a vertex has in any one other cluster at most $k$, where $(e-1)\eta\le1/256$ and $k\ge1$.

For $x$ in $U$, put $A(x)=|N_B(x)\cap W|$ and $a=\max_x A(x)$. For each core cluster $C$ write $A_C$ for its average of $A$. Let
```math
K=\max\{1,\max_C A_C/h\},\qquad
p=\lceil10000\max(k,K)\log s\rceil .
```
Suppose $100\sqrt{sp\log s}\le h\le s/4$ and the **global** mean attachment satisfies
```math
\frac{1}{L}\sum_C A_C\le \frac{h}{32(e-1)}.
```
Let $b$ be the maximum blue degree from $W$ into $U$, let $D=\Delta(B[W])$, and put # Global average attachment to the blue buffer

**Status:** Structural partial for ordinary Bollobás–Eldridge–Catlin packing. Direct written audit only; no independent review, formal verification, priority claim, or unrestricted resolution.

As in the [uniform-red-reserve theorem](UNIFORM-RED-RESERVE.md), take $s+2\le L\le4s$, red and blue graphs of order $Ls$, and red degree cap $s$. Let blue have a core $U$ of $L$ clusters of size $s-h$ and a buffer $W$ of size $N=Lh$. In the core, let the external maximum degree be at most $\eta s$ and the maximum number of neighbors a vertex has in any one other cluster at most $k$, where $(e-1)\eta\le1/256$ and $k\ge1$.

For $x$ in $U$, put $A(x)=|N_B(x)\cap W|$ and $a=\max_x A(x)$. For each core cluster $C$ write $A_C$ for its average of $A$. Let
```math
K=\max\{1,\max_C A_C/h\},\qquad
p=\lceil10000\max(k,K)\log s\rceil .
```
Suppose $100\sqrt{sp\log s}\le h\le s/4$ and the **global** mean attachment satisfies
```math
\frac{1}{L}\sum_C A_C\le \frac{h}{32(e-1)}.
```
Let $b$ be the maximum blue degree from $W$ into $U$, let $D=\Delta(B[W])$, and put T=\min\{s,\lceil h+10\sqrt{h\log s}\rceil\}`$. For sufficiently large $s$, a sufficient condition for packing is
```math
sh/8+6a\log s+T(b+2D)\lt Lh.
```
In particular this last inequality holds for $a\le s$ and $b+2D\le3s/4$ at the indicated widths. If $k$ is fixed and $a\le s$, one may take $h=\lceil1000s^{2/3}(\log s)^{2/3}\rceil$ without any restriction on how the total attachment is concentrated into individual clusters: $K\le s/h$, and this width meets the displayed condition for large $s$. The tradeoff permits a smaller buffer when the maximum cluster mean is smaller; for $K,k$ bounded the required width is still of order $\sqrt{s}\log s$. No red degree slack is assumed.

## Simultaneously control the layout and the buffer load

The larger value of $p$ is still $o(s)$ by the width upper and lower bounds. The red reserve and groups are constructed exactly as in the uniform-reserve theorem with this $p$. Its proof uses $q_i\ge s/(2p)$, $q_i\le5s/p$, $h^2\ge10000sp\log s$ and the identical reserve tail bound. These hold here. Thus each red vertex has at most $T$ red neighbors in the reserve $Z$ and at most $5s/p$ in any of the equal independent core classes. There are exactly $L$ such classes. Under a uniformly random layout matching them to blue clusters, the canonical collision endpoint tests in the core proof still pass with probability $1-o(1)$, since $p\ge10000k\log s$.

Impose an additional simultaneous test for each red reserve vertex $z$. If $J$ runs through the red core classes, use coefficients $r_J=|N_R(z)\cap J|/s$ and weights $A_C/h$ on the blue clusters. The coefficients sum to at most one and are each at most $5/p$. The weights lie in $[0,K]$, with mean at most $1/[32(e-1)]$. The [weighted sampling bound](https://github.com/1337isnot1337/solved-conjectures/blob/1a768d00054bc3cf251bc7225f0c8ce83147790d/research/bec-mesoscopic-red-colors-smooth-blue-interfaces.md#a-weighted-sampling-bound) gives
```math
\Pr\!\left[\sum_J r_J A_{C(J)}/h \ge 1/16\right]
\le \exp(-p/(160K)).
```
Even after union-bounding over at most $4s^2$ reserve vertices, the probability of any failure is $o(1)$. Choose one layout passing both families of tests. In it the sum of the cluster-average weights seen by the red core neighbors of every reserve vertex is at most $sh/16$. This is a statement about the realized layout, not about uniformity of a layout conditioned on the endpoint tests.

## Condition on the successful within-cluster packing and glue

Above this fixed layout, use the [conditional moment bound](AVERAGE-BUFFER-ATTACHMENT.md#a-moment-bound-after-imposing-the-core-packing). Its proof bounds the moment of the normalized attachment sum by the exponential of at most twice the *sum* of the cluster mean weights divided by $a$, before replacing that sum by a worst-case bound. Thus, conditional on no core collisions and for $a>0$, the moment at a reserve vertex is at most $\exp(sh/(8a))$. Exponential Markov and a union bound permit a core packing in which every red reserve vertex sees attachment load at most $sh/8+6a\log s$. If $a=0$ that load is zero and no moment bound is necessary.

In the deterministic buffer switch, the first walk count is now at most $sh/8+6a\log s+TD$ and the second is at most $T(b+D)$. Their sum is strictly below the buffer size by hypothesis. Freeze the core and repeatedly swap inside the buffer to remove all collisions. This is ordinary packing, with no prescribed lists or additional slack in the red maximum degree.

The smoothness of the core interfaces, direction of the average-attachment bound, and existence of the clustered blue core remain assumptions. This refines the [per-cluster mean theorem](AVERAGE-BUFFER-ATTACHMENT.md); it does not assert a general BEC resolution. The distinctions from [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1), [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and the [unverified Kun announcement](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044) are unchanged.
