# The optimal deficit and gaps in plane orders

For an integer $v\ge3$, let $b(v)$ be the largest achievable minimum block size in a nontrivial pairwise balanced design on $v$ points, and let $e(v)=\max(0,\sqrt v-b(v))$. Let $q(v)$ be the least order of an actual projective plane with $q(v)^2+q(v)+1\ge v$. This definition includes planes of every kind. Write $g(v)=\max(0,q(v)-\sqrt v)$ and $L(x)=\log x/\log\log x$ for large $x$.

For every fixed $\eta>0$ and all sufficiently large $v$,

```math
e(v)\le g(v)+(1/2+\eta)L(v).
```

Along any sequence on which $1+g(v)=v^{o(1)}$, we also have $e(v)\ge g(v)-O(1)$. In particular, if $g(v)/L(v)$ tends to infinity on such a sequence, then $e(v)/g(v)$ tends to one. If ordinary plane orders have bounded gaps, this leaves an error of order at most $L(v)$ between that hypothesis and the original constant-error conjecture.

Erdős and Larson already use pencil deletion and random deletion in their two proofs of the power-saving bound. Here we delete full pencil lines first, then control only the residual deletion by sampling and alteration in an arbitrary plane. The polynomial threshold in Shrikhande and Singhi's embedding theorem gives the reverse estimate. [Original constructions, pp. 130–132](https://users.renyi.hu/~p_erdos/1982-13.pdf) · [embedding theorem, Theorem 1.1](https://doi.org/10.1007/BF02579251)

## Rounding the number of deleted points

Put $q=q(v)$. A prime between $\lceil\sqrt v\rceil$ and $2\lceil\sqrt v\rceil$ supplies a plane, so $q\le2\sqrt v+2$. We also have $v\le Q(q)=q^2+q+1$. If $v=Q(q)$ use the whole plane. Otherwise choose a point $O$, remove it, and write

```math
q(q+1)-v=rq+s,\qquad 0\le s\lt q.
```

Remove the $q$ points other than $O$ on each of $r$ lines of its pencil. The available set $T$ has size $N=v+s$. This is at least a fixed positive fraction of $q^2$ for all large $q$. A line outside the deleted pencil lines has lost at most $\max(r,1)$ points. Lines through $O$ that survive lost one, and a line avoiding $O$ lost exactly $r$.

For every fixed $\delta>0$, there is a subset of $T$ of size $q$ meeting each line in at most

```math
k=\left\lceil (1+\delta) L(q)\right\rceil
```

points. To prove it, sample points of $T$ independently with probability $2q/N$. The expected sample size is $2q$. On any line the number $X$ of sampled points is binomial with mean at most an absolute constant $M$, because the line has only $q+1$ points. For large $k$,

```math
\mathbb E[X\,\mathbf{1}_{X>k}]
\le M(eM/k)^k.
```

Indeed, designate one sampled point and bound the probability of at least $k$ other samples on its line by the expected number of sampled $k$-subsets, at most $M^k/k!$. Delete every sampled point on a line carrying more than $k$ samples. The expected total loss is at most $Q(q)M(eM/k)^k=q^{1-\delta+o(1)}=o(q)$, counting multiple deletions as an upper bound. Some sample therefore leaves at least $q$ points after alteration. Choose any $s$ of these as the remaining deletions.

Every surviving line now has at least $q+1-\max(r,1)-k\ge v/q-1-k$ points since $q+1-r=\lceil v/q\rceil$. This lower bound grows linearly in $q$. The traces form a nontrivial pairwise balanced design for all large $v$. Finally,

```math
\sqrt v-v/q=(q-\sqrt v)-(q-\sqrt v)^2/q\le g(v),
\qquad L(q)=(1/2+o(1))L(v).
```

Taking $\delta$ sufficiently small in terms of $\eta$ proves the upper bound.

## The reverse estimate

On a sequence with $1+g(v)=v^{o(1)}$, the upper bound gives $1+e(v)=v^{o(1)}$. A design attaining $b(v)$ satisfies the hypothesis of Shrikhande and Singhi with $C=\lceil e(v)\rceil+1$. Their theorem requires $v$ to exceed a fixed polynomial in $C$, which it eventually does even for this varying $C$. Its ambient plane has order at most $\sqrt v+C+O(1)$ and at least $v$ points. By minimality of $q(v)$, this gives $g(v)\le e(v)+O(1)$.

More generally, for any function $F(v)=v^{o(1)}$ with $F(v)\ge L(v)$ eventually, $e(v)=O(F(v))$ is equivalent to $g(v)=O(F(v))$. The forward implication uses the embedding directly with $C=\lceil e(v)\rceil+1$. The reverse uses the rounding bound. The original question asks about bounded $e(v)$, below the range of this comparison.
