# Intersections witnessed in an independent set

A graph here is finite and simple. Write $\mu(G)$ for the minimum size of a maximal independent set, $I_k(G)$ for the independent $k$-sets, and $d_k(x)$ for the number of them through $x$. A star through $x$ consists of all admitted sets containing $x$.

**Theorem 1.** Fix a nonempty independent set $O$ of a graph $G$. Let $\mathcal F$ consist of nonempty independent sets of size at most $R$, with every two members meeting in $O$, including a member paired with itself. There are weights $\pi_x\ge 0$ on $O$ of total at most one, the same for every rank, such that

```math
 |\mathcal F\cap I_k(G)|\le\sum_{x\in O}\pi_x d_k(x)
 \qquad (1\le k\le R,\ \mu(G)\ge R+k).                         \tag{1}
```

In particular, if some independent set meets every pairwise intersection in a given family of independent $r$-sets, then the Holroyd–Talbot bound holds for that family at $\mu(G)\ge 2r$. If $\mu(G)>2r$ and the family is as large as a maximum star, all its members have a common point.

The projection hypothesis is substantial. It need not hold for an arbitrary intersecting family. The [double-partition application](double-partitions.md) uses size-preserving compressions to obtain it.

## 1. Imported allocation

Take the traces $A\cap O$ of members $A$ of $\mathcal F$. Add dummy labels on a set $D$ of size $2R$ disjoint from the graph. Let $\mathcal A$ consist of all subsets of $O\cup D$ of sizes at most $R$ containing a trace. This is an intersecting family of nonempty sets. It is upward closed through size $R$.

Use the averaged, unpadded weights of [Peng and Wu, *Exterior traces, strict Erdős–Ko–Rado theorems, and stability of nilpotent exterior subspaces*, Theorem 2.1 with empty second family](https://doi.org/10.5281/zenodo.25029036). For singleton bags this gives

```math
 |\{A\in\mathcal A:A\subseteq L,\ |A|=j\}|
 \le \binom{|L|-1}{j-1}\pi(L), \qquad
 1\le j\le R,\quad |L|\ge R+j,                              \tag{2}
```

where $\pi(L)$ sums the weights on $L$ and $\pi(O\cup D)\le 1$. See also the mixed-rank theorem in [Peng and Wu, *Uniform trace inequalities*, Theorem 2](https://doi.org/10.5281/zenodo.25019793). We need the following features of the unpadded choice.

* Every dummy has weight zero. In the cited construction a trace $T$ contributes $v_T\wedge\bigwedge^{R-|T|}V$ to a span $W$ in the middle exterior power of a $2R$-dimensional space. Every superset of $T$ contributes a subspace of this summand. Thus $W$, and the difference $Z$ of its orthogonal projection and the projection onto its Hodge image, depend only on the original columns. Dummy columns have zero reveal increments.
* If $j=R$, $|L|>2R$ and (2) is tight with a positive count, [their Lemma 2.5](https://doi.org/10.5281/zenodo.25029036) puts a single label in all members of $\mathcal A$.
* If $j=R$, $|L|=2R$ and (2) is tight with a positive count, then $\pi((O\cup D)\setminus L)=0$. Indeed, for $N=\binom{2R}{R}$ and count $b$, the chain at the beginning of their proof of Lemma 2.5 gives
  $`2b\le\mathbb E\|\mathbb E[Z\mid L]\|^2\le N\pi(L)`$.
  Here conditioning reveals the columns of $L$ and the norm is Hilbert–Schmidt. Tightness gives equality in the second inequality. The set $L$ contains a member of $\mathcal A$, so [their Lemma 2.2](https://doi.org/10.5281/zenodo.25029036) makes $Z$ measurable on $L$. The weights outside $L$ vanish.

The last implication uses the averaging over orders. The proof does not require every possible choice of weights satisfying (2) to have this property.

## 2. Tilting the trace sizes

Fix $k$ as in (1), a nonempty $s$-set $S\subseteq O$ and $0\le p\le 2R$ with $m=s+p\ge R+k$. Write $a_t$ for the number of $t$-sets of $\mathcal A$ in $S$, with $a_0=0$. Write $c_t=\binom{s-1}{t-1}$ for $t\ge 1$ and $c_0=0$. All out-of-range binomial coefficients are zero. Define

```math
 M=\sum_{t=0}^{\min(k,s)} \binom{p}{k-t} a_t,\qquad
 C=\sum_{t=0}^{\min(k,s)} \binom{p}{k-t} c_t=\binom{m-1}{k-1}.
```

Applying (2) to $S$ and $p$ dummies gives $M/C\le\pi(S)$. We claim that for any nonnegative, nonincreasing function $f$ of $t$,

```math
 \sum_t f(t)\binom{p}{k-t}a_t
 \le \frac{M}{C}\sum_t f(t)\binom{p}{k-t}c_t.                \tag{3}
```

This keeps the actual unweighted ratio, even when that ratio is far below one.

Choose a cyclic order of $S$. Let $h_t$ be the number of starts of length-$`t`$ intervals belonging to $\mathcal A$. Set $h_0=0$ and count all $s$ starts of a full interval when it belongs. Put $w_t=\binom{s}{t}\binom{p}{k-t}$ and define

```math
 \rho=\frac{\sum_t w_t h_t}{\sum_t w_t t}.
```

The denominator is $sC>0$. We first prove $\rho\le 1$ for each cyclic order.

* For $2t\le s$, $h_t\le t$. When a winning interval exists, start it at zero. The other possible starts lie in the $t-1$ pairs $(-j,t-j)$ with $1\le j\lt t$. In every pair the two intervals are disjoint.
* For $s/2\lt t\le\min(k,s)$, complementary intervals give $h_t+h_{s-t}\le s$. Also $w_t\le w_{s-t}$ since $k-t\le k-s+t$ and their sum $2k-s$ is at most $p$. Thus any positive excess at $t$ is covered by the deficit at $s-t$.

Next, if $h_t>0$ and $t\lt\min(k,s)$, upward closure gives $h_{t+1}\ge\min(s,h_t+1)$. A nonempty set of starts and its one-step translate gain at least one position unless the set was already full. Consequently $h_t/t$ for $t>0$ is nondecreasing until it reaches one, and it stays at least one thereafter if it ever reaches one. Indeed $h_t\lt t$ and $h_t>0$ imply $(h_t+1)/(t+1)>h_t/t$.

It follows that $h_t-\rho t$ changes sign at most once from negative to positive, allowing zero terms. Since its $w_t$-weighted sum vanishes, multiplying by a nonincreasing $f(t)$ makes the sum nonpositive. Average this inequality over all cyclic orders. We have $\mathbb E h_t=s a_t/\binom{s}{t}$ and $\mathbb E\rho=M/C$. The multiplier of $\rho$ is independent of the order. Dividing by $s$ gives (3), including the case of a zero weighted star count.

## 3. Grouping outside sets

For an independent set $U$ outside $O$ put $S(U)=O\setminus N(U)$, the vertices in $O$ having no neighbor in $U$. Group the outside sets by their **exact** available set $S(U)=S$. Let $b_l$ count the outside sets of size $l$ in this group. Each such set has exactly the subsets of $S$ as possible completions in $O$. The first expression below bounds the number selected in this group at rank $k$. The second is the group's exact contribution to the weighted star count.

```math
 \sum_{0\le t\le\min(k,s)} b_{k-t} a_t
 \quad\text{and}\quad
 \pi(S)\sum_{0\le t\le\min(k,s)} b_{k-t} c_t.                 \tag{4}
```

For $S=\varnothing$ both actual counts are zero. If $s\ge R+k$, use (2) directly at every positive $t\le k$.

For the remaining groups let $p=R+k-s>0$. For each outside set $U$ counted by $b_l$, extend $U\cup S$ to a maximal independent set. No vertex of $O\setminus S$ can be added, since it already has a neighbor in $U$. Every added vertex outside $O$ avoids $S$. In particular at least $p-l$ one-vertex extensions of $U$ preserve its **exact** available set when $l\lt p$. Double counting yields

```math
 (p-l)b_l\le(l+1)b_{l+1},\qquad
 \frac{b_l}{\binom{p}{l}}\le
 \frac{b_{l+1}}{\binom{p}{l+1}} \quad (0\le l\lt p).           \tag{5}
```

For the terms of (4) with $0\le k-t\le p$, take $f(t)=b_{k-t}/\binom{p}{k-t}$ in (3). By (5) this is nonincreasing on the relevant interval and can be extended constantly at either end. Then apply $M/C\le\pi(S)$. In the terms with $k-t>p$ we have $s>R+t$, so (2) itself applies for $t>0$. This proves the required comparison in every group. Summing gives (1).

For the strict assertion, extend $O$ to a maximal independent set before applying the theorem with $R=r$. The projection property persists. The group with this entire set available has just the empty outside set. It is a pure test of size at least $\mu(G)>2r$. If a positive maximum star is attained, all the inequalities are tight and the weights total one. In particular this pure test has positive count and equality in (2). The second feature in Section 1 gives a common label. Since every original trace is among the generators, that label belongs to every original member.

## What the grouping adds

In the witness construction of [Peng and Wu, Section 4](https://doi.org/10.5281/zenodo.25019793), the set $U\cup S(U)$ is itself maximal, so a trace estimate can be applied to each outside set separately. That maximality need not hold here. A whole part of a complete multipartite graph can remain available after just one of its vertices has been taken. The extension count (5) and the order-by-order comparison (3) allow such short outside sets to be included.
