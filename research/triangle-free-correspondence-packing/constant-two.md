# Correspondence packing at the logarithmic scale

**Theorem.** Fix $C>2$. For every sufficiently large $d$, put $k=\lceil Cd/\log d\rceil$. Every $k$-fold correspondence cover of every finite triangle-free graph of maximum degree at most $d$ admits a partition into $k$ independent transversals.

In particular both the correspondence and list packing numbers are at most $(2+o(1))d/\log d$. This answers the order-of-magnitude question following Theorem 7 of [Cambie, Cames van Batenburg, Davies and Kang](https://arxiv.org/pdf/2110.05230v2#page=4). Their [Conjecture 12](https://arxiv.org/pdf/2110.05230v2#page=8) asks for leading constant **one**. The argument here leaves that constant open.

The proof completes the fixed-reserve argument in the [previous research handoff](https://github.com/1337isnot1337/solved-conjectures/tree/ba5c03f62e822eab6932964f5bfcb1f7f253654f/research/triangle-free-correspondence-packing). It uses the [round estimates](round.md), [rectangle estimates](rectangles.md), [upper bound on rectangles](flow.md) and [sparse completion lemma](completion.md). No assertion about the Gibbs approach is needed.

## Boards and the induction

At each vertex put a $k$ by $k$ board, with rows the transversal indices and columns the local colors. For each edge of the graph, join the corresponding forbidden pairs of colors within every row across the two boards. These conflicts form a matching of cells between any two boards. A perfect matching on each board, with no two selected cells in conflict, is exactly the required partition. In fact the proof works for arbitrary matchings of cells between boards, even without preservation of rows.

Use the notation of the round estimates. In particular, with a fixed sufficiently small $\varepsilon>0$, put

```math
r=\log d,\quad \theta=r^{-140},\quad L=r^{32},\quad
\mu=d^{-\varepsilon},\quad \gamma=\mu^{1/3},\quad E=\theta^2 r^{44},
\quad D=\log(k\mu).
```

Choose constants $b,a$ with

```math
\frac{1}{C(1-\varepsilon)}\lt b\lt\frac12,
\qquad \sqrt{2b}\lt a\lt1.
```

Thus $d/(kD)\to1/(C(1-\varepsilon))$. Write
```math
p_t=(1-\theta)^t,\qquad F(p)=\sqrt{a^2-2b(1-p)},\qquad \eta=(1-a)/8.
```
Stop at the first $T$ with $p_T\le r^{-4}$. In particular $p_T\ge r^{-4}/2$, $T=O(\theta^{-1}\log r)$, and $TE=O(r^{-96}\log r)$.

The weights $w$ start at $1/k$ on all cells. At time $t$ we will find on every remaining board a doubly stochastic matrix $M$ satisfying
```math
M_i\le \frac{w_i}{p_t F(p_t)}.
\tag{1}
```
At time zero the uniform matrix suffices. Given these matrices, perform the round with proposals of probabilities $\theta M_i$, accepting only isolated proposals and removing their rows and columns. Use the stated weight cutoff and load pruning with no optional deletions. A conflict with any accepted cell kills the corresponding weight permanently. Thus all selections at different times are compatible.

Since $F(0)>0$, (1) gives the fixed domination constant needed in the round estimates. At time zero every resource has weight one and pressure at most $d/k\le r$, and every cell has load at most $d/k$. The iteration bounds of the round estimates keep their upper hypotheses valid as long as (1) can be supplied. We prove the needed lower bounds next, by looking back through any successful prefix of rounds.

## Paying for the cutoff

For positive weights define $g(w)=w\log(\mu/w)/D$ and put $g(0)=0$. Every positive weight is at least $1/k$, so $0\le g(w)\le w$ and $g(1/k)=1/k$. Denote by $G$ the sum of $g$ over the indicated cells. Let $u_i$ be the old-domain update of cell $i$ and $P_i$ its chance of seeing no conflicting proposal. Conditional on the current state,

```math
\mathbb E g(u_i)\ge g(w_i)-w_i\frac{\log(1/P_i)}{D},
\qquad
\log(1/P_i)\le (1+o(1))\frac{\theta H_i}{p_t F(p_t)},
\quad H_i=\sum_{j\sim i}w_j.
\tag{2}
```

The first inequality is an equality without the cutoff. When $w_i/P_i>\mu$, the right side of the first inequality is negative. The second follows by expanding the negative logarithms of the factors, since the largest proposal probability is $o(1)$ uniformly.

In addition to the previous tests, require a lower bound on the sum of $g(u_i)$ over each old rectangle $X$ of sides $x,y$ and $h=\max(x,y)$. Demand that the sum be at least its conditional mean minus $\gamma h$. The variables are independent within a board since each external flag tests at most one cell there. They lie in $[0,\mu]$ and have sum of expectations at most $2h$ by the resource bounds. Hence the same Bernstein and union bounds as for the [upper rectangle estimate](flow.md) give a failure probability smaller than every inverse power of $d$ per board. Include this test, the upper rectangle test and the simultaneous pressure test with the round tests in a single bad event per board. These events depend only on flags up to distance two, so have dependency degree $O(d^4)$. The symmetric local lemma gives a simultaneous choice in each round. All bounds below refer to such choices.

Write $Y_s,Y_X$ for the oriented pressures and $D_s,D_X$ for weights lost in load pruning at a resource or in a rectangle. For a resource $s$ surviving through time $t$, the function-sum estimate of the round and (2) imply, for $j\lt t$,

```math
\frac{G_s(j+1)}{p_{j+1}}\ge \frac{G_s(j)}{p_j}
 -(1+o(1))\frac{\theta Y_s(j)}{D p_j^2 F(p_j)}
 -\frac{E+D_s(j)}{p_{j+1}}.
\tag{3}
```

For any rectangle $X$ of the time-$`t`$ board its rows and columns survived every earlier round. The new old-domain test therefore gives
```math
G_X(j+1)\ge G_X(j)
 -(1+o(1))\frac{\theta Y_X(j)}{D p_j F(p_j)}
 -\gamma h-D_X(j).
\tag{4}
```

In particular the rectangle estimate needs no probabilistic independence after the rows and columns are chosen.

## Uniform reserves

The round and rectangle estimates give

```math
\begin{aligned}
Y_s(j)&\le p_j^3 d/k+jE, &
\sum_{j\lt t} D_s(j)&\le (r+TE)/L,
\\ Y_X(j)&\le p_j^2(d/k)xy/k+jEh, &
\sum_{j\lt t} D_X(j)&\le (r+TE)h/L.
\end{aligned}
```

Here $Y_X(0)\le dxy/k^2$ and $xy/k\le h$. In (3) the summed errors from $jE$, $E$ and pruning are at most a constant times

```math
\frac{T^2\theta E}{D p_T^2}+\frac{TE}{p_T}
+\frac{r+TE}{L p_T}=o(1).
```

In (4) the corresponding errors, divided by $h$, are bounded by a constant times

```math
\frac{T^2\theta E}{D p_T}+T\gamma+\frac{r+TE}{L}=o(p_T).
```

The principal loss in either calculation, in units of the initial mass, is at most
```math
(1+o(1))\frac{d}{kD}\sum_{j\lt t}\frac{\theta p_j}{F(p_j)}
\le b\int_{p_t}^1\frac{dp}{F(p)}
=a-F(p_t).
```
Indeed each step has length $p_j-p_{j+1}=\theta p_j$, and $1/F$ is decreasing. The strict choice of $b$ absorbs the uniform error in (2). Since $g(w)\le w$, writing $p=p_t$, $F=F(p_t)$ and $m$ for the current order, we obtain, uniformly in the board, time and sets,

```math
\begin{aligned}
m/k &=p+O(TE),
\\ w(s)&\ge p(F+8\eta-o(1)),
\\ w(X)&\ge(F+8\eta)xy/k-o(p)h,
\\ w(X)&\le xy/k+T\gamma h .
\end{aligned}
\tag{5}
```

The first line uses the size estimate and the last uses the upper rectangle estimate. Starting with $a\lt1$ leaves the same positive reserve even at very early times.

## Every flow cut and the final matching

For a rectangle with $x+y>m$ assume $x\le y$ by transposition. Put $z=m-y\lt x$. If $x\ge\eta m$, then $xy/k\ge\eta(m/k)h$, so (5) yields $w(X)\ge (F+6\eta)xy/k$ for large $d$. Since $xy/m\ge x+y-m$ and $xy/m\ge x/2$, this gives both
```math
w(X)\ge p F(x+y-m),\qquad w(X)\ge\eta p x.
\tag{6}
```
For $x\lt\eta m$, subtract the complementary $x$ by $z$ rectangle from the sum on the $x$ rows. Its weight is at most $xz/k+T\gamma x$, also valid if $z=0$. Thus
```math
w(X)\ge x\big[p(F+8\eta-o(1))-\eta m/k-T\gamma\big]\ge p(F+5\eta)x,
```
which again gives (6).

By max-flow min-cut the first inequality of (6) gives (1). In the network from source to rows to columns to sink, give the outside arcs capacity $p F$ each and the cell arcs capacity $w_i$. A cut having $x$ rows on the source side and $y$ columns on the sink side has capacity at least $mpF$ precisely when its rectangle satisfies that inequality. This closes the induction.

At $T$ divide all remaining weights by $p_T$. Their maximum is at most $d^{-\varepsilon/2}$ for large $d$. The second inequality of (6) gives the Hall rectangle requirement of the [completion lemma](completion.md) with constant $\eta$. The pressure at any resource in these rescaled weights is at most
```math
p_T d/k+TE/p_T^2=O(r^{-3})=o(1/\log d).
```
The lemma supplies simultaneous conflict-free perfect matchings on the remaining boards. Together with the accepted cells these constitute the required packing.

For each fixed $C>2$ the conclusion holds for all sufficiently large $d$, giving the asserted asymptotic upper bound. The requirement $2b\lt1$ in this proof is where the factor of two enters.
