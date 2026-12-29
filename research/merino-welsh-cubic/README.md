# Merino–Welsh for arbitrary edge replacements of locally tree-like cubic graphs

**Two matroid bounds.** [Péter Csikvári, Theorems 1.3 and 1.4](https://arxiv.org/pdf/2502.19196v2#page=2) proves $`T_M(a,0)T_M(0,a)\ge T_M(1,1)^2`$ for every matroid without loops or coloops and $`a\ge2.355`$. At $`a=2`$ he proves the inequality if every circuit and cocircuit has size between $`\ell`$ and $`(\ell-2)^2(\ell^2-4\ell+2)`$ for some $`\ell\ge4`$. In particular this condition excludes a pair of parallel edges.

**Later work.** See the [comparison with Chen and with da Fonseca and Goyal](AUDIT.md#subsequent-results) for the scope of the qualitative inequality.

**Partial theorem for [issue 44](https://github.com/1337isnot1337/solved-conjectures/issues/44).** For a connected loopless multigraph write $A,C,T$ for its numbers of acyclic orientations, totally cyclic orientations and spanning trees. These are $T_G(2,0),T_G(0,2),T_G(1,1)$, respectively. In a connected graph a totally cyclic orientation is exactly a strongly connected orientation. Parallel edges are distinguishable, and a directed digon is a cycle.

Let $H$ range along any sequence of connected simple cubic graphs with $n=|V(H)|\to\infty$ such that for every fixed $L$ the number of cycles of length at most $L$ is $o(n)$. Independently for each core edge, choose one of the following replacements.

* A bundle of $k\ge2$ parallel edges.
* A path of length $\ell\ge1$, using fresh internal vertices.

The choices are arbitrary, with no upper bound and no distributional assumption. Require only that the resulting graph $G$ be bridgeless. Equivalently, each core bridge must get a bundle. Then

```math
 \liminf_{n\to\infty}\frac1n\log\frac{A(G)C(G)}{T(G)^2}
 \ \ge\ \frac1{1000}.
 \tag{1}
```

In particular the multiplicative Merino–Welsh inequality holds strictly for **all** these replacements of cubic cores of sufficiently large girth. Otherwise a sequence of exceptions with girth tending to infinity would contradict (1). The statement concerns girth in $H$. The graphs $G$ can have linearly many digons.

The result includes the mixed case of doubling some edges and subdividing every other edge once. That case arises in the [matroid minimum-counterexample reductions](https://arxiv.org/abs/2610.27706) and [decorated cores](https://arxiv.org/abs/2609.38047). It follows, for example, that any sequence of violations among these replacements with simple cubic cores of growing order must have a positive density of bounded-length core cycles for some fixed length bound. Indeed otherwise one could choose the $`j`$th example of a subsequence with fewer than $n/j$ cycles through length $j$. The theorem gives no claim that all cores must be cubic. The general [Conde–Merino product conjecture](https://www.matem.unam.mx/~merino/online_papers/conjecture_5.pdf#page=4) remains open in this work.

## Proof

Write $P$ for the set of bundle edges of $H$, $S$ for the path edges, $a_v$ for the degree of $v$ in $P$, and $m=3n/2$. All logarithms are natural. The error terms below are valid for every sequence of the permitted choices. They depend on the core and can be taken uniformly in the lengths and multiplicities.

1. [Orientation bounds](orientations.md). With $p=11/20$, $q=1-p$, define

```math
\begin{aligned}
 D&=p\log(2p)+q\log(2q),
 \\ u_a&=q^a,\qquad v_a=\tfrac12 a p q^{2a-2},
 \\ b_a&=1-ap/2+4/1331-u_a-v_a,
 \\ \eta_a&=aD/2+u_a\log(4/3)+v_a\log(8/7)+b_a\log(16/15).
\end{aligned}
```

Then

```math
\begin{aligned}
 \log A(G)&\ge (|P|+\sum_{e\in S}\ell_e)\log 2-o(n),
 \\ \log C(G)&\ge (|S|+\sum_{e\in P} k_e)\log 2
               -\sum_v\eta_{a_v}-o(n).
\end{aligned}
\tag{2}
```

The main difficulty in (2) is passing from local constraints to strong connectivity. We contract the bundles that are oriented in both directions and count orientations avoiding small source and sink components. Identifying a connected set of $o(n)$ vertices can then enforce strong connectivity. A deletion–contraction bound controls the cost of undoing the identification.

2. [Tree bound](trees.md). Temporarily cap every length and multiplicity at three, writing $j_e$ for its capped value. Put $w_e=j_e$ on $P$ and $w_e=1/j_e$ on $S$. Let $c_0,c_1,c_2,c_3$ be positive constants from the table below. Set

```math
 U=w/c_i,\quad V=w/c_j,\quad
 h=\frac{\sqrt{1+4UV}-1}{2},\qquad
 M(w;i,j)=\log(1+h)+U+V-2h .
```

For the capped graph $G_0$,

```math
 \log T(G_0)\le
 \sum_v(\log c_{a_v}-1)+
 \sum_{uv\in E(H)}M(w_{uv};a_u,a_v)
 +\sum_{e\in S}\log j_e + O(1).
 \tag{3}
```

This upper bound on the weighted tree determinant actually works on every such cubic core, regardless of girth. Each incidence receives a variable. The variables sum to one at every vertex. A two-variable concavity inequality gives the adjustable constants $c_i$ in (3).

3. **Comparison.** Use the following rational numbers, shown as exact terminating decimals.

| $a$ | $c_a$ | $t_a$ |
| --- | --- | --- |
| 0 | 1.5 | 0 |
| 1 | 1.789 | 0.1468 |
| 2 | 2.221 | 0.1283 |
| 3 | 2.474 | 0 |

Define

```math
 H_a=\frac{(3/2+a)\log2-\eta_a-2(\log c_a-1)}6,\qquad
 z^P_a=H_a+(3-a)t_a,\qquad z^S_a=H_a-a t_a .
```

In particular $a z^P_a+(3-a)z^S_a=3H_a$. The following inequalities have just 30 instances. The rightmost column gives lower bounds on the minimum of left side minus right side in millionths. For a bundle take $1\le i\le j\le3$ and for a path take $0\le i\le j\le2$.

| Replacement | Left side | Right side | Minimum gap, lower bound in millionths |
| --- | --- | --- | --- |
| Bundle of size $k=2$ | $z^P_i+z^P_j+(k-2)(\log2)/2$ | $M(k;i,j)$ | 656 |
| Bundle of size $k=3$ | $z^P_i+z^P_j+(k-2)(\log2)/2$ | $M(k;i,j)$ | 18593 |
| Path of length $\ell=1$ | $z^S_i+z^S_j+(\ell-2)(\log2)/2+\log(2/\ell)$ | $M(1/\ell;i,j)$ | 12072 |
| Path of length $\ell=2$ | $z^S_i+z^S_j+(\ell-2)(\log2)/2+\log(2/\ell)$ | $M(1/\ell;i,j)$ | 356 |
| Path of length $\ell=3$ | $z^S_i+z^S_j+(\ell-2)(\log2)/2+\log(2/\ell)$ | $M(1/\ell;i,j)$ | 64350 |

Run `python3 check.py` for [integer and rational comparisons](check.py). To check them by hand, bound $\sqrt d$ between successive multiples of $10^{-10}$ by squaring, using that $\log(1+h)-2h$ decreases. For $x\ge1$ use $u=(x-1)/(x+1)$ and

```math
 0\le\log x-2\sum_{i=0}^{63}\frac{u^{2i+1}}{2i+1}
 \le\frac{2u^{129}}{129(1-u^2)} .
```

This follows by integrating the geometric series. For smaller $x$ negate the bounds for the reciprocal. The verifier also brackets $x$ itself on the decimal grid before evaluating this series.

Each gap exceeds $1/3000$. Sum twice the inequalities over the edges in (3). The $z$ terms contribute $6\sum_v H_{a_v}$. The $2\sum_{e\in S}\log j_e$ term combines with the path correction to give $2|S|\log2$. Since $\sum_v(3/2+a_v)=m+2|P|$, the result is

```math
 2\log T(G_0)\le
 \sum_e (j_e+1)\log2-\sum_v\eta_{a_v}
 -2m/3000+O(1).
 \tag{4}
```

For either type of edge the tree count is an affine function of the size with nonnegative coefficients, by the [tree formula](trees.md). Increasing a size $d\ge3$ by one multiplies the count by at most $(d+1)/d\le4/3\lt\sqrt2$. Thus (4) holds with the true sizes in place of $j_e$ and $G$ in place of $G_0$. Subtract from (2) and use $2m=3n$ to obtain (1).

See the [sources and scope audit](AUDIT.md). This is a research result with author checks. It has no independent review or Lean verification.
