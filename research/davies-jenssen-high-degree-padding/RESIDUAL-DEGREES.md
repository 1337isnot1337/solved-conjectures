# How inserting neighbours changes the available degrees

For [issue 1919](https://github.com/1337isnot1337/solved-conjectures/issues/1919), let $G$ be a nonempty finite simple triangle-free graph of order $n$ and independence number $a$. Let $m$ be the mean size of a uniformly chosen independent set, including the empty set. [Davies, Jenssen, Perkins and Roberts, Conjecture 1](https://arxiv.org/pdf/1606.01043v2#page=10) asks whether $a\ge 4m/3$ always holds.

**Partial theorem.** Each of the following conditions suffices for $a>4m/3$.

* The maximum degree is at most 28.
* The average degree is at most $271/10$, with no restriction on the maximum degree.
* The order is at most 309.

More generally, write $D_v$ for the degree of $v$ in $G$, put $t_+=\max(t,0)$ and let $E_D=\sum_v(D_v-D)_+$. We prove the three inequalities

```math
\begin{aligned}
916896m &\lt 650000a+3648n+123E_{29},
\\ 916744m &\lt 650000a+3644n+121E_{30},
\\ 916460m &\lt 650000a+3635n+118E_{32}.
\end{aligned}
```

The first suffices whenever $14592n+492E_{29}\le150688a$. Keep the [earlier thinning bound](THINNING.md) in the comparison. For instance, it suffices at $n\le10a$ regardless of the excess terms. The thresholds here are sufficient. The general question remains open in this work.

## A constraint on residual degrees

For an independent set $I$, let $H=H(I)$ be the induced graph of available vertices, those outside $I$ with no neighbour in $I$. Write $d_v$ for degrees in $H$. In sums over $H$ use the convention $d-1=0$ when $d=0$. Define $b(d)=2^{d-1}-1$ with that convention.

**Lemma.** For any nonincreasing function $w$ from nonnegative integers to nonnegative integers,

```math
\mathbb E\sum_{v\in H}d_v b(d_v)w(d_v-1)
\le \mathbb E\sum_{v\in H}(D_v-d_v)w(d_v).
\tag{1}
```

To see why this restricts the distribution, take $w(d)=1$ for $d\le k$ and zero otherwise. The left side counts up to degree $k+1$, while the right side sees only degrees through $k$. In a graph of maximum degree $D$, an abundance of degrees $k+1$ therefore forces mass at lower degrees. Earlier estimates used the number of available vertices and the sum of $2^{d_v}$, leaving this restriction unused.

**Proof.** Orient each edge of $H$ both ways. On the orientation from $v$ to $u$, choose a nonempty subset $B$ of the available neighbours of $u$ other than $v$. There are $b(d_u)$ choices. Put $J=I\cup B$. The neighbours of $u$ are independent, and no member of $B$ is adjacent to $v$, by triangle-freeness. Thus $J$ is independent, $v$ is still available, and $u$ is no longer available. As the available set can only shrink, the new degree $d'_v$ is at most $d_v-1$.

The record $(J,v,u)$ recovers $B=J\cap N_G(u)$ and $I=J\setminus N_G(u)$, because $u$ was available. For fixed $J,v$, there are at most $D_v-d'_v$ choices of the mark $u$. Each incoming choice has weight $w(d_v-1)\le w(d'_v)$. Summing and dividing by the number of independent sets bounds

```math
\mathbb E\sum_{v\in H}\sum_{u\in N_H(v)} b(d_u)w(d_v-1)
\le \mathbb E\sum_{v\in H}(D_v-d_v)w(d_v).
```

On the two orientations of each edge, replacing $b(d_u)$ by $b(d_v)$ can only decrease the sum. Indeed $b$ is nondecreasing and $w(d-1)$ is nonincreasing. This gives (1).

## Combining the counts

Take $x=19/200$ and $z=1+x$. The [thinning proof](THINNING.md#the-scalar-estimate), using [Radziszowski and Kreher's edge bound](EDGE-BOUND.md), gives

```math
\begin{aligned}
13(a-m)&\ge \mathbb E\sum_{v\in H} F(d_v),
\\ F(d)&=6z^d-7x-\frac d2\left(z^{2(d-1)}+2xz^{d-1}\right),
\\ \mathbb E |H|&=m,\qquad \mathbb E\sum_{v\in H}2^{d_v}=n-m.
\end{aligned}
```

For any reference degree $D$, the right side of (1) is at most

```math
\mathbb E\sum_{v\in H}(D-d_v)_+w(d_v)+\tfrac12 w(0) E_D.
```

Indeed, inserting $v$ injects sets leaving $v$ available into a disjoint family of sets containing $v$. Thus each vertex is available with probability at most a half.

Use the following rows, taking $w(d)=0$ at all $d\ge4$.

| $D$ | $w(0)=w(1)=w(2)$ | $w(3)$ | $A$ | $B$ |
|---:|---:|---:|---:|---:|
| 29 | 492 | 297 | 526496 | 7296 |
| 30 | 484 | 292 | 526200 | 7288 |
| 32 | 472 | 282 | 525650 | 7270 |

For every $d\ge0$ each row satisfies

```math
100000F(d)+B2^d+d b(d)w(d-1)-(D-d)_+w(d)>A.
\tag{2}
```

For degrees zero through eight, direct substitution gives minimum slack $913875319/320000000$ and $4113875319/320000000$ at degree four for $D=29$ and $D=32$, respectively. For $D=30$ the minimum slack is $450237/32000$ at degree three. For $d\ge9$ we can drop $6z^d$ from $F$, use the largest $A$ and the smallest $B$, and discard the nonnegative insertion term. The penalty involving $w(d)$ vanishes. At nine the inequality still holds. Each increment of $d$ multiplies the cost $d(z^{2(d-1)}+2xz^{d-1})$ by at most $(10/9)z^2\lt2$, so induction suffices. The [Lean tests](TriangleResidualTests.lean) use the slightly larger upper factor $(10/9)(6/5)$.

Summing (2), applying (1) and using $m>0$ gives

```math
(1300000+A+B)m\lt1300000a+Bn+\tfrac12 w(0)E_D.
```

Dividing each row by two gives the claimed inequalities.

## Removing the independence number from the conditions

We use [Shearer's degree argument](https://doi.org/10.1016/0095-8956(91)90080-4) in the integer form [described here](THINNING.md#degree-and-order). Write $f(0)=10^6$ and set

```math
f(d)=\left\lfloor\frac{10^6+d(d-1)f(d-1)}{1+d^2}\right\rfloor
\quad (1\le d\le42).
```

Continue with $f(d)=73277-1240(d-42)$ for $d>42$. The differences $g(d)=f(d-1)-f(d)$ are nonincreasing for $d\ge1$ and $(d+1)f(d)\le10^6+d(d-1)g(d)$, taking $g(0)=0$. These checks are finite through 42. At 43 the drop is 1240, below $g(42)=1250$, and the slack in the last inequality is positive and increasing thereafter. The deletion proof only needs the two inequalities, so negative values far along the linear tail cause no problem. It gives $10^6 a\ge\sum_v f(D_v)$.

**Maximum degree.** Through degree 28 every weight is at least 96850. Thus $14592n\le150688a$, and $E_{29}=0$.

**Average degree.** The table and its linear continuation satisfy

```math
f(d)\ge99087+2690(27-d)+1450(d-32)_+.
```

This holds by direct substitution through 42, with equal slopes thereafter. If the average degree is at most $271/10$, then $10^6 a\ge98818n+1450E_{32}$. When $10a\ge n$, use the earlier thinning bound. Otherwise $1450E_{32}\lt1182n$. Substitution into the lower bound for $a$ gives

```math
149380a-14540n-472E_{32}
\ge \left(\frac{149380\cdot98818}{10^6}-14540\right)n
-\left(472-\frac{149380\cdot1450}{10^6}\right)E_{32}>0.
```

The inequality for $D=32$ now gives the claim.

## Orders through 309

Each neighbourhood is independent, so every degree is at most $a$. The maximum-degree result covers $a\le28$, and the [earlier density bound](THINNING.md) covers $a\ge31$ since $309\le10\cdot31$. At $a=30$ we have $E_{30}=0$ and

```math
4\cdot3644\cdot309\le (3\cdot916744-4\cdot650000)\cdot30.
```

The row for $D=30$ therefore suffices. At $a=29$ the row for $D=29$ covers orders through 299. To finish, we give a short certificate that $a\le29$ forces $n\le298$.

### The edge certificate

We use the classical deficiency method of summing over closed-neighbourhood deletions, starting from [Radziszowski and Kreher's minimum-edge bound](https://cs.rit.edu/~spr/PUBL/paper18.pdf#page=1). See also [Bucić and Sudakov, Appendix A](https://arxiv.org/pdf/2007.03667#page=28) and the [formal deletion identities](TriangleEdgeStep.lean). The certificate provides the order estimate needed here. No claim of an improved Ramsey bound is intended.

For each $k$ from 11 through 29, a pair $(L,M)$ certifies $Ln\le5e+M$ whenever $a\le k$, where $e$ is the number of edges. For $k=11$ take $(30,715)$ by the minimum-edge bound. The following 18 pairs, in increasing order of $k$, complete the certificate.

```text
(33, 902)    (37, 1164)   (40, 1410)   (44, 1750)   (49, 2208)   (54, 2730)
(59, 3320)   (65, 4080)   (72, 5048)   (80, 6265)   (89, 7781)   (99, 9648)
(110, 11925) (122, 14684) (135, 17995) (150, 22185) (167, 27425) (208, 40459)
```

For the step to $k$, assume $a\le k$ and let $(L,M)$ be the preceding pair. Deleting $v$ and its neighbours leaves independence number at most $k-1$, since $v$ can be added to any independent set in the remainder. Exactly $1+D_v$ vertices and $\sum_{u\sim v} D_u$ edges disappear, as the neighbours form an independent set. Summing the preceding bound over all $v$ gives

```math
L(n(n-1)-2e)\le 5\left(ne-\sum_v D_v^2\right)+Mn.
```

For every nonnegative integer $t$, integrality gives $D_v^2\ge(2t+1)D_v-t(t+1)$. Consequently

```math
Ln^2+10(2t+1)e\le n(M+L+5t(t+1))+(5n+2L)e.
\tag{3}
```

Here are the finite checks for the next pair $(L',M')$. We have $2e\le nk$ and $2n\le k(k+3)$. The second follows by induction from the empty graph at $k=0$, as deleting a closed neighbourhood costs at most $k+1$ vertices. For each order in this range with $L'n>M'$, a violation would require

```math
e\le u=\min\left(\left\lfloor\frac{L'n-M'-1}{5}\right\rfloor,
                  \left\lfloor\frac{nk}{2}\right\rfloor\right).
```

Take $t=\lfloor2u/n\rfloor$. The [Lean proof](TriangleOrder.lean) checks both $10(2t+1)\le5n+2L$ and strict failure of (3) at $e=u$. The coefficient comparison forces the same failure for every smaller $e$. Thus each pair implies the next. At $k=29$ we obtain $208n\le5e+40459$ and $2e\le29n$, so $271n\le80918$ and $n\le298$.

## Sources and scope

The [original conjecture](https://doi.org/10.1090/proc/13728) concerns all triangle-free graphs. A uniform bound of this strength would improve the Ramsey upper coefficient in the authors' Lemma 1. Our estimates still lose control when the independence density is low and many degrees are large. The reusable step is (1), which applies without either degree restriction and can be tested against other estimates for the same residual graph.

Cinna Davis and OpenAI Codex developed the [residual graph argument in #1934](https://github.com/1337isnot1337/solved-conjectures/pull/1934). [FarzanAhmedHossain's #2591](https://github.com/1337isnot1337/solved-conjectures/pull/2591) supplied the original Lean definitions and counting identities. [Clear1nsight's #2823](https://github.com/1337isnot1337/solved-conjectures/pull/2823) supplied thinning, the Lean edge proof and the finite degree argument through 26. Clear1nsight with OpenAI Codex developed the marked insertion inequality, the three scalar tests and the extensions here.

On 26 December 2026 the [earlier source screen](RATIO-AUDIT.md) was supplemented by a comparison with the published module on main at `addcbdd40`, the research package at `f6d18a80a`, the #1919 discussion and open and closed PRs. Searches used the authors, arXiv identifier, triangle-free maximum-to-mean ratio, independent sets, four-thirds and `meanIndepSize`. These included indexed papers and author pages and GitHub searches across Mathlib, Formal Conjectures, OpenAI Math, Open Math Agents, Formalpedia, Principia Math, the Omega tracker, TauCeti, formal-papers and CSLib Frontier. The [minimum-degree counterexample](https://arxiv.org/pdf/2608.16977#page=37) concerns Conjecture 2. This bounded search found no prior resolution of Conjecture 1 or the same degree-change estimate. It does not establish priority.

## Verification

Run `python3 -I -B check_thinning.py` here and follow the [Lean reproduction instructions](THINNING.md#reproduction). In the `TriangleFreeIndependenceRatio.Moves` namespace, [transport](TriangleResidualMoves.lean) proves (1), [criterion](TriangleResidualBounds.lean) performs the summation, [the three linear bounds](TriangleResidualTests.lean) give the displayed estimates, and [the corollaries](TriangleResidualDegrees.lean) cover the excess, degree, order through 299 and average-degree conditions. [TriangleOrder](TriangleOrder.lean) proves `order_at_29` and `four_thirds_of_order_309`.

The independent finite check counted 165,692 marked insertions across all 6,228 labelled triangle-free graphs of orders one through six and 1,196 more on the 13-vertex edge-bound equality example. It checked recovery, the strict degree drop and every initial-segment weight. It also tested the nonzero excess terms on six disjoint copies of the complete bipartite graph with parts 22 and 34. That graph has order 336, maximum degree 34 and average degree $187/7$. It also meets the earlier density condition.

The Python check of the edge certificate tests every integer edge count violating the proposed line under the order and degree caps. It checks 6,344,576 cases over the 18 steps. For each case it balances the degrees at the floor and ceiling of $2e/n$, minimizing the sum of squares with total $2e$.

The local Lean run passed all 16 signature and axiom checks and kernel replay of all 21 modules, including the six earlier statements. Independent mathematical review is pending.
