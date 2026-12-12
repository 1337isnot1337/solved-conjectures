# Simultaneous closures of two triples

Research bound for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155) and [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). This controls a third-order term in counting cuts. It applies at all four unresolved odd orders. It does not settle any of them.

Adjoin the root $z$ as in the [five-triple reduction](README.md). Fix any one-factorization on $n+1$ points with $n=2s+1$ and $s\ge5$. Write $x_A$ for the number of colours pairing # Simultaneous closures of two triples

Research bound for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155) and [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). This controls a third-order term in counting cuts. It applies at all four unresolved odd orders. It does not settle any of them.

Adjoin the root $z$ as in the [five-triple reduction](README.md). Fix any one-factorization on $n+1$ points with $n=2s+1$ and $s\ge5$. Write $x_A$ for the number of colours pairing A\cup\{z\}`$ internally when $A$ is an ordinary triple, $b_A$ for the indicator of $x_A>0$ and $m=\sum_A b_A$. For an ordinary six-set $S$ write $y_S$ for its number of internal pairing colours. We count unordered splits into triples. Define

```math
D=\sum_{|S|=6} y_S\sum_{\{A,B\}:\, A\sqcup B=S} b_A b_B .
```

Here and below $A,B$ in a split each have size three. A six-set closed by two colours contributes twice. Repeated closures at a triple contribute only once to its indicator.

**Proposition.** Every such colouring satisfies

```math
D\le
\frac{(n-6)m+ns}{2}+
\min\left\{n(s-1)(s-2),\frac{(s-2)(3m-ns)}2\right\}.
```

In particular, at order 15 this gives $D\le975$ since $m\le105$. The number of splits of closed six-sets surviving both triple tests, counted with the same six-set multiplicity, is exactly

```math
L=\sum_{|S|=6} y_S\sum_{\{A,B\}:\,A\sqcup B=S} (1-b_A)(1-b_B)
=10n\binom s3-(3s+n-12)m+(s-3)ns+D .
```

When $n=15$ and $m=105$, this gives $L\le4125$. This term counts a source of failure among candidate starts for the [nine-point test](conditional-overlap.md).

## Matching one colour at a time

Each pair of ordinary points lies in exactly three closed triples counted with multiplicity. Take the colour of their edge or either colour joining an endpoint to the root. These are distinct and each gives one extension. In particular $\sum_A x_A=ns$.

Fix a colour $c$ with root mate $r$. Its other edges are $s$ ordinary pairs. A six-set closed by $c$ consists of three such pairs. A split of it either takes one point of each pair on each side, or takes a whole pair on each side and divides the third pair.

For the first kind, an ordinary triple $A$ is eligible precisely when $r$ is outside $A$ and no pair of $c$ lies in $A$. Among all colours, the three colours from the root to $A$ and the three colours internal to $A$ have intersection of size $x_A$. Thus $A$ is eligible for $n-6+x_A$ colours. For each, its three partners determine the other side uniquely. Each contributing split uses two eligible triples with $b=1$. Summing gives the first term of the bound on $D$.

For the identity for $L$, a triple $A$ can also lie in a six-set closed by a colour having a pair inside $A$ but no root mate in $A$. There are $3-x_A$ such colours, each with $s-2$ choices of the final pair. Hence

```math
\sum_{S\supset A} y_S=(n-6+x_A)+(s-2)(3-x_A).
```

Expand the two indicators in $L$, noting that each triple in a six-set specifies exactly one split and that $\sum_S y_S=n\binom s3$.

## The divided pair

For colour $c$, draw an arrow from pair $i$ to a point $u$ of another pair $j$ when $`i\cup\{u\}`$ is a closed triple. At most two arrows leave $i$, because $`i\cup\{r\}`$ already accounts for at least one of the three extensions with multiplicity. Write $t$ for the number of arrows. Over all colours their total is $3m-ns$, by the same $3-x_A$ count.

A contributing split of the second kind is exactly a choice of two arrows from **distinct** source pairs to opposite points of a single target pair. Each arrow has at most $s-2$ partners, giving $(s-2)t/2$ such choices. We next prove the uniform bound $(s-1)(s-2)$ per colour.

Let $a_j$ be the number of arrows to the two points of $j$. Then $a_j\le2(s-1)$ and $\sum_j a_j=t\le2s$. The contribution at $j$ is at most

```math
p(a_j)=\left\lfloor a_j^2/4\right\rfloor-\max(0,a_j-s+1).
```

Indeed the product of the two incoming counts is at most the first term, and any excess over $s-1$ forces that many sources to send to both endpoints.

* If $a_j=2s-2$, all sources except $j$ itself have used both arrows. The other targets can have only one source, so the total is at most $p(2s-2)=(s-1)(s-2)$.
* If the maximum is $2s-3$, at most three arrows remain. These contribute at most two, giving $(s-2)^2+2\le(s-1)(s-2)$.
* Otherwise, for $1\le a\le 2s-4$,
  $p(a)/a\le(s-1)(s-2)/(2s)$.
  Up to $s-1$ use $a/4\le(s-1)/4$. From $s-1$ to $2s-4$ use the convex upper bound $a/4-1+(s-1)/a$. At the left endpoint this is $(s-1)/4$. At the right it is $(s^2-5s+7)/(2s-4)$, below the claimed slope by $(s-4)/(2s(s-2))$. Sum over the at most $2s$ arrows.

Summing both bounds for the second kind proves the proposition. The argument uses only the matching and edge partition properties of the one-factorization. No independent mathematical review or Lean verification was performed.

## Direct checks

For a cyclic example use ordinary points modulo $n$ and in colour $i$ pair the root to $i$ and each remaining $j$ to $2i-j$ modulo $n$. I generated the triples of the root mate and one ordinary edge, then counted each union of three ordinary edges by testing its ten splits. The two parts of $D$ were checked separately by taking partners of transversal triples and counting arrows to opposite endpoints. The examples include repeated triple closures.

| Order | Distinct closed triples | First kind | Second kind | $D$ | $L$ |
| --- | --- | --- | --- | --- | --- |
| 15 | 95 | 480 | 180 | 660 | 4050 |
| 21 | 196 | 1575 | 378 | 1953 | 20979 |
| 27 | 333 | 3672 | 648 | 4320 | 67068 |
| 33 | 506 | 7095 | 990 | 8085 | 164835 |

In these examples the first term in the bound on $D$ is exact. In fact reflection about $i$ preserves the full cyclic colouring up to permuting colours and takes a transversal triple to its three partners in colour $i$. Hence eligibility of a closed triple for that first term always supplies a closed partner triple.
