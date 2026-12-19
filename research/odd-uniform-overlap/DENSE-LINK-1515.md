# Concentration of a large uniform link on a small vertex set

**Preliminary partial result, 12 December 2026.** Worker 19A. This note addresses the lower construction in [issue 1515](https://github.com/1337isnot1337/solved-conjectures/issues/1515). It gives a lower bound for the first overlap when one input has a complete block and the other has a dense link. The arbitrary-input problem remains open.

Let $d\ge 2$ be fixed, $r=2d+1$, $L=\log n$ and
$`(n/L^{C})^{1/r}\le t\le(nL)^{1/r}`$
for any fixed positive $C$. Set $D=1+\log(nL/t^r)$. For all sufficiently large $n$ and integer $t$, a simple $(d+1)$-uniform hypergraph on $n$ vertices with at least $c n^d t^{d+1}$ edges has a set of at most $t$ vertices spanning at least $c' tL/D$ edges. Here $c>0$ is fixed and $c'>0$ may depend on $c,d,C$.

Pass to a $(d+1)$-partite subgraph carrying a constant fraction of the edges by random partition, and pad parts by isolates to size $n$. Choose $a=\lfloor t/(d+1)\rfloor$ vertices in each of the first $d-1$ parts uniformly and independently. The expected number of edges retained is at least a constant times
```math
 n^d t^{d+1}(a/n)^{d-1}\gg n t^{2d}.
```
Fix choices attaining this bound. Count the surviving edges in an $n$ by $n$ matrix of nonnegative integer weights on the remaining two parts. We seek at most $a$ rows and $a$ columns with total weight at least $c' tL/D$.

Put $u=\eta L/D$, with a sufficiently small constant $\eta>0$. We may suppose that weights exceeding $u$ contribute less than $au$ in total. Indeed, if they contribute at least that much, take at most $a$ such entries to reach $au$ and select their rows and columns. Delete those weights otherwise. The resulting matrix still has weight $\gg nt^{2d}$. As each row has weight at most $nu$, at least $\gg t^{2d}/u$ rows have weight $K\ge c_0 t^{2d}$ for a fixed $c_0>0$.

Choose $a$ columns uniformly. Consider one of these rows and let $b$ be its number of positive entries, so $K/u\le b\le K$. The number $H$ of those entries in the sample is hypergeometric with mean $\mu=ab/n$ and variance at most $\mu$. We show that
```math
 \Pr(H\ge h)\ge n^{-1/5},\qquad h=\lceil 2ub/K\rceil .
```
Here $2\le h\le 3u$ for large $n$. If $\mu\ge 2h$, the bound follows from the second moment inequality. Otherwise $b/n\le 6u/a=o(1)$, and the hypergeometric formula gives, with falling factorials,
```math
 \Pr(H=h)=\binom ah\frac{(b)_h(n-b)_{a-h}}{(n)_a}
 \ge (\mu/(2h))^h\exp(-5\mu).
```
Indeed $b\gg t^{2d}/u\gg a+h$ and the unused factors are bounded below by $(1-(b+a)/n)^a$. Now
```math
 2h/\mu\ll un/(aK)\ll nL/t^r=\exp(D-1).
```
The negative logarithm of the displayed lower bound is at most a constant times $hD\le3\eta L$, with the constant independent of $\eta\le1$. This proves the probability estimate on choosing $\eta$ small.

Condition on $H\ge h$ and select a uniform $h$-subset of the sampled positive entries. By symmetry it is a uniform $h$-subset of the row support. Its total weight has mean $hK/b\ge2u$ and is at most $hu$. Thus with conditional probability at least $1/h$ it has weight at least $u$. The expected number of rows with sampled weight at least $u$ is consequently at least
```math
 \gg t^{2d}n^{-1/5}/u^2\gg a,
```
since $(2d-1)/(2d+1)>1/5$. Choose the columns and then any $a$ successful rows. Restoring the first $d-1$ parts gives the claimed vertex set.

In particular if one $r$-graph contains a complete block on at least $t+d$ points and the other has a $d$-set in $\gg n^d t^{d+1}$ edges, their common piece has $\gg tL/D$ edges. Apply the theorem to the link of that $d$-set, then embed the chosen vertices together with the kernel into the block. The link is simple and may be padded by isolates on the kernel to use the same vertex count. Discard any such isolates before embedding.

The argument is for the initial pair in the block-versus-kernel construction. Deleted remainders may no longer contain a complete block. For arbitrary pairs one must handle an incomplete block and many possible kernels, preserving all projected labels. No claim of priority, independent review or Lean verification.
