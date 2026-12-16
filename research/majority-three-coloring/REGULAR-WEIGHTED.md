# Majority three-choosability at degrees 79 through 86

This argument supplies the list bounds for 79 through 82. It also gives an independent check at 83 through 86, where the [Lean proof](REGULAR-LEAN.md) permits arbitrary arc permutations.

**Theorem.** Let $`k\in\{79,81,83,85\}`$. The majority three-list conclusion of [the pivotal argument](REGULAR-PIVOTAL.md) holds if all outdegrees belong to $`\{k,k+1\}`$ and the maximum indegree is at most $k+1$. Combined with that argument this covers every regular degree at least 79.

Delete an arbitrary outgoing arc at each vertex of degree $k+1$ and use the notation of the pivotal proof. Put $s=(k-1)/2$, $B=k+1$. Use the same systems $S$ of partially active constraints with at most one per vertex and color, and the same induction on their size. For each pivotal event of an absent pair with $m$ previously active successors we will bound its conditional probability, given avoidance of $S$, by $w_m$. As before $w_m=0$ for $m<s$. We will have $\sum_m w_m\le X$ and $\max_m w_m\le Y$. Consequently dropping a constraint or deactivating one successor costs a factor at most $P$ or $Q$, respectively, by the smaller systems in the induction. Here

```math
P=\frac{1}{1-X},\qquad Q=1+\frac{Y}{1-X},\qquad C=L^2Q^2.
```

Use the following constants, checked together with all numerical estimates in [check_regular_weighted.py](check_regular_weighted.py).

| $k$ | $10^7 X$ | $10^7 Y$ | $L$ |
| ---: | ---: | ---: | ---: |
| 79 | 12400 | 2686 | $1.046$ |
| 81 | 9800 | 2295 | $1.040$ |
| 83 | 9200 | 2200 | $1.040$ |
| 85 | 8200 | 2160 | $1.040$ |

We have $1<Q\le P$ and $P^2Q^{2B-2}\le L$. For a target pair $(v,a)$, ignoring $v$ in all opposing constraints costs at most $P^2Q^{2B}$. This drops any opposing constraint centered at $v$, so ignoring any successor of $v$ in opposing constraints now costs at most $P^2Q^{2B-2}$, since at most $B-1$ other predecessors use that successor. Hence ignoring the two forced vertices $U$ of a pivotal event costs at most $C$, and each further mark on a successor costs at most $L$.

## Marked increments

For a target pivotal event $A$ let $U$ denote its two forced vertices and $T$ its $m$ other active successors. Fix exterior colors and alternative colors on $T$, relax the forced vertices in the target-color constraints, and use the decreasing indicator $J$ and increasing indicator $H$ from the crossing proof. For a set $D\subseteq T$ let $G(D)=Z(S^{U\cup D})$. If $R_0$ is the ordinary set of successes on $T$, then

```math
G(D)=\mathbb E[J(R_0)H(R_0\cup D)],
```

where the expectation includes the exterior, fresh colors on $U$, and alternatives on $T$. Take a uniform random order of $T$, independently of all choices, and let $D_d$ be its first $d$ positions. Write $g_d=\mathbb E G(D_d)$.

Write $N_d=|R_0\cup D_d|$. Order the members of $R_0$ uniformly first, using fresh independent randomness, then append the remaining positions in marking order. The prefixes $I_j$ of length $j$ form an inclusion chain and $R_0\cup D_d=I_{N_d}$ for every $d$, including steps that mark an initial success. A relabeling of $T$ preserves the joint sampling law and the entire size path $(N_d)_d$, while it applies that same relabeling to the constructed permutation. Conditional on any size path of positive probability, all permutations are therefore equally likely. Thus the chain $(I_j)_j$ is independent of the size path. For $0\le i<s$ set

```math
t_i=\mathbb E[J(I_i)(H(I_{i+1})-H(I_i))]\ge0.
```

These expectations still include all exterior, alternative and fresh colors. Whenever $|R_0|\le s$, telescoping $J(I_j)H(I_j)$ up the chain from $j=|R_0|$ to $s$ adds at most the corresponding increments of $H$ weighted by $J(I_i)$, because $J$ decreases. Recalling that $I_s$ has the target success law and that relaxing $U$ can only help, we obtain

```math
F(m,s)\Pr[\text{avoid }S\mid A]\le g_0+\sum_{i\lt s}F(m,i)t_i.
```

Here $b(m,i)$ and $F(m,i)$ are again the binomial mass and cumulative probability at parameter $1/3$, with zero for negative indices. When $R_0\cup D_d$ grows from size $i$ to $i+1$, $J(R_0)\ge J(I_i)$. This transition has probability $(2/3)b(m-d-1,i-d)$, since the next marked position must be an ordinary failure. Thus

```math
g_{d+1}-g_d\ge\sum_{i\lt s} (2/3)b(m-d-1,i-d)t_i.
```

Take any nonnegative coefficients $a_d$, $0\le d<s$, satisfying

```math
\sum_d a_d (2/3)b(m-d-1,i-d)\ge F(m,i)\qquad(0\le i\lt s).\tag{1}
```

It follows that

```math
F(m,s)\Pr[\text{avoid }S\mid A]\le g_0+\sum_d a_d(g_{d+1}-g_d).\tag{2}
```

Suppose $g_0\le CZ(S)$ and $`G(D\cup\{x\})\le L G(D)`$ whenever $x\in T\setminus D$. Then $g_{d+1}-g_d\le (L-1)L^d CZ(S)$. Consequently a valid pivotal bound is

```math
w_m=\frac{C b(m,s)}{9F(m,s)}\left(1+(L-1)\sum_d a_d L^d\right).\tag{3}
```

All coefficients and arithmetic below are verified by [check_regular_weighted.py](check_regular_weighted.py), using integer and fraction operations. In particular the checks of (1) need no optimization software.

## Ordinary increments

Use (3) for $s\le m\le 2s$, except when $m=2s$ and $k<85$. Set $a_d=1$ for $0\le d<20$, use

```math
a_{20}=\frac{F(m-20,s-21)}{(2/3)b(m-21,s-21)},
```

and take the other coefficients zero. The checker verifies (1) for these cases. For the exceptional cases take $w_{2s}=Y$, justified below.

## Lower costs in shorter rows

Throughout the rest of the argument take $m=2s$ and $`k\in\{79,81,83\}`$. For $r=0,1,2,3,4,5$ and $r\ge6$ respectively put

```math
\phi(r)=1,\ 0.975,\ 0.735,\ 0.545,\ 0.400,\ 0.290,\ 0.210.
```

The checker verifies for each $0\le r\le m$ that

```math
\max_{0\le n\le m-r}w_n\le Y\phi(r),\qquad
\sum_{n=0}^{m-r}w_n\le X\phi(r).
```

In a constraint with at most $k-r$ active successors the whole-event bound is therefore $X\phi(r)$ by taking successive pivotal events. Its drop costs at most $1+(P-1)\phi(r)$ since $1/(1-X\phi(r))\le 1+X\phi(r)/(1-X)$. A single successor deactivation costs at most $1+(Q-1)\phi(r)$ by the smaller pivotal bound. Only systems with fewer constraints are used here, as in the original induction.

For each opposing constraint still in $S^U$, call the number of its positions in $T$ its width $w$, counting both its center and its active successors. These widths are fixed before further marking. For $1\le w\le m$ define

```math
q_{dw}=\sum_{r=0}^{d}
\frac{\binom{w-1}{r}\binom{m-w}{d-r}}{\binom{m-1}{d}}\phi(r).
```

It is the mean discount when marking a specified position next, since the $d$ earlier marks are a uniform sample from the other $m-1$ positions. It is positive and nonincreasing in $w$, by nesting the sets sampled from that count as occurrences in the constraint.

## Weighted increases in avoidance

For a success set $V$ and a position $x$ outside $V$, write $W(V)$ for the largest fixed width of an opposing constraint violated at $V$, evaluated with the fixed color data as for $H$. We use this width only if $H(V)=0$ and $`H(V\cup\{x\})=1`$. Every violated constraint then uses $x$, so $W(V)\ge1$.

Define $M_d$ just like $g_{d+1}-g_d$, except that whenever $J(R_0)=1$ and $H(R_0\cup D_d)$ increases to one upon the next mark $x$, count this gain with weight $1/q_{d,W(R_0\cup D_d)}$. We claim

```math
M_d\le (L-1)L^d CZ(S).\tag{4}
```

Fix the next position $x$. List all occurrences of $x$ in opposing constraints of $S^U$ in nondecreasing fixed width, breaking ties independently of the earlier marks. For occurrence $j$ let $w(j)$ be its width and let $p_j=P$ for a center, $p_j=Q$ for a successor. Given $D_d$, apply the relaxations at $x$ in this order to $S^{U\cup D_d}$. If a prior mark has already removed a constraint, its step has no effect. For every coloring newly admitted during this process, the width of the step admitting it is the largest width of a constraint it previously violated. Indeed each step changes only that one constraint, and all the original violations must disappear.

Let $r_j$ be the number of earlier marks among the other positions of this constraint in $T$. If it is still present then all $r_j$ were successor deactivations. Hence the probability increase at step $j$ is at most

```math
G(D_d)\left(\prod_{\ell\lt j}p_\ell\right)(p_j-1)\phi(r_j).
```

This remains valid if the step has no effect. Weight the increase by $1/q_{d,w(j)}$. Replace $G(D_d)$ by its uniform upper bound $L^d CZ(S)$ before averaging over the earlier marks. Conditional on $x$, each ratio $\phi(r_j)/q_{d,w(j)}$ has mean one. Summing the resulting terms telescopes to $(\prod_j p_j-1)L^d CZ(S)$, which proves (4) since $\prod_j p_j\le L$.

## Witnesses at higher levels

Split $t_i=\sum_{w=1}^m t_{iw}$ according to $W(I_i)=w$ when the gain is positive. Put

```math
p_{dj}=\frac{2}{3}b(m-d-1,j-d).
```

A transition from size $i$ to $i+1$ already contributes at least $\sum_w p_{di}t_{iw}/q_{dw}$ to $M_d$, by the earlier argument using $J(R_0)\ge J(I_i)$.

There is an additional contribution from transitions starting at sizes $j\ge s$. For any single choice of $i<s$, these transitions together contribute at least $\sum_w u_{diw} t_{iw}/q_{dw}$, where

```math
u_{diw}=\sum_{j=s}^{m-1}
p_{dj}\,F(d,d+i-j)\,
\frac{\binom{m-i-w}{j-i}}{\binom{m-i-1}{j-i}}.\tag{5}
```

Set this extra term to zero when $w>m-i$. Binomial coefficients with nonnegative top index are zero when the lower index is larger.

To prove (5), condition on growth from size $j$ to $j+1$. Write $V=R_0\cup D_d$ and $x$ for the next marked vertex, an ordinary failure outside $V$. Conditional on growth at $j$, the size of $R_0$ has law $j-d+\mathrm{Bin}(d,1/3)$, since there are $j-d$ ordinary successes outside $D_d$ and the indicators inside $D_d$ remain independent and unrestricted. Thus $|R_0|\le i$ with conditional probability $F(d,d+i-j)$.

On this last condition, choose a uniform $i$-subset $I$ of $V$ containing $R_0$. By permutation symmetry, $I$ is a uniform $i$-set, $x$ uniform outside it, and given $(I,x)$ the extra $j-i$ positions of $V$ are uniform outside $`I\cup\{x\}`$. These choices remain independent of the exterior, fresh colors and alternatives. If $`J(I)(H(I\cup\{x\})-H(I))=1`$ and $W(I)=w$, select a violated opposing constraint of width $w$ using only $I,x$ and the fixed color data. Its failed positions include $x$, since it ceases to be violated on adding $x$. At most $w-1$ other positions must be kept as failures to preserve the violation, because successes cannot contribute to an opposing violation.

The extra $j-i$ successes avoid those positions with probability at least the binomial ratio in (5). In this case $H(V)=0$, $`H(V\cup\{x\})=1`$ by monotonicity, and $J(R_0)\ge J(I)$. Moreover $W(V)\ge w$, so the weight is at least $1/q_{dw}$. This proves (5).

## A finite choice of coefficients

Take $`d_*=s-25`$. The following table gives $a_0,a_5$ and five coefficients $c_i$ indexed from $s-5$ to $s-1$, in units of $1/1000$. Set $`a_{d_*}=\sum_i c_i`$, and all unspecified coefficients to zero.

| $k$ | $a_0$ | $a_5$ | $c_{s-5}$ | $c_{s-4}$ | $c_{s-3}$ | $c_{s-2}$ | $c_{s-1}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 79 | 2090 | 7561 | 223 | 884 | 1934 | 3227 | 4020 |
| 81 | 2000 | 8600 | 200 | 600 | 1400 | 2300 | 6300 |
| 83 | 1900 | 9900 | 100 | 400 | 900 | 1600 | 8800 |

We use the higher-level contribution at $d=5$ with index $i=s-1$, and at $`d=d_*`$ take the weighted average of the five bounds with weights $`c_i/a_{d_*}`$. In particular $\sum_d a_d M_d$ dominates $\sum_{i,w}F(m,i)t_{iw}$ provided

```math
\sum_d \frac{a_d p_{di}}{q_{dw}}
+\mathbf1_{i=s-1}\frac{a_5 u_{5iw}}{q_{5w}}
+\frac{c_i u_{d_*iw}}{q_{d_*w}}\ge F(m,i)
\qquad(0\le i\lt s,\ 1\le w\le m).
```

The checker verifies all of these rational comparisons. Thus in (2) we can replace the unweighted increments by $M_d$. Applying (4) gives the same expression as in (3) for the final conditional pivotal bound.

For $k=79,81,83$ respectively this last expression is below $0.000268381$, $0.000219050$, $0.000206281$. In each case it is below $Y$, as required. The sums of all chosen pivotal bounds at the four odd degrees in increasing order are below $0.001231$, $0.000969$, $0.000887$, $0.000814$, respectively. These comparisons and the individual bounds $w_m\le Y$ complete the induction.
