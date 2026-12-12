# Flags, entropy and ordered exposure

These are the inputs for [the proof](proof.md). Fix $d\ge3$. All dimensions of subspaces are vector dimensions. A projective point is a one-dimensional subspace, and $a\perp b$ means that the dual point $b$ vanishes on $a$. Write $Q_j=1+q+\cdots+q^j$. The construction is due to Bradač. We follow OpenAI (OAI) for the use of entropy, the marking scans and the endpoint cores. See the [source comparison](sources.md).

## 1. Stream, occupancy and entropy

Let $q$ tend to infinity through primes. Write $\sigma=\log q$, $Y=\log\sigma$. Work along any sequence with $\lambda\to\infty$, $\lambda\le\log Y$, and set

```math
 \kappa=Y\lambda^{12},\qquad
 N=\lfloor q^d\sigma\rfloor,\qquad
 k=\lfloor q\sigma\kappa\rfloor .
```

A flag $(a,b)$ is an incident point and dual point in $\mathrm{PG}(d,q)$, so $a\perp b$. There are $M=Q_dQ_{d-1}$ flags, where $Q_j=1+q+\cdots+q^j$. Draw $N$ independent uniform flags. Join $i<j$ when $a_i\perp b_j$ and $a_j\not\perp b_i$. In a clique each new point is outside the span of the previous ones, since the immediately preceding dual point annihilates that span. The last dual point annihilates the entire clique. Thus no clique has size $d+1$. A subsequence with no edge is **consistent**. Reversing it and interchanging the two systems preserves consistency.

We recall two estimates used throughout. For nonempty opposite sets $A,B$ the incidence count satisfies

```math
 \left|e(A,B)-\frac{Q_{d-1}}{Q_d}|A||B|\right|
 \le q^{(d-1)/2}\sqrt{|A||B|}.
```

For a probability law $\mu$ on the first system the sum over second points of squared deviations of $\mu(y^\perp)$ from $Q_{d-1}/Q_d$ is at most $q^{d-1}\max_x\mu(x)$. Both follow by squaring the incidence matrix against its transpose, which gives $q^{d-1}I+Q_{d-2}\mathbf 1\mathbf 1^\top$. If $P_0,Q_0$ are probability measures and $E$ is an event, we also use

```math
 (1-e^{-1})Q_0(E)\le {\rm KL}(P_0\Vert Q_0)+P_0(E).
```

Indeed, tilting $Q_0$ by $\exp(-\mathbf 1_E)$ and using nonnegativity of relative entropy proves this inequality.

For each dual subspace $V$, its rectangle consists of flags $(a,b)$ with $a\perp V$ and $b\subseteq V$. There are at most $4q^{d-1}$ flags per rectangle, by multiplying the two point counts, and at most $q^{O_d(1)}$ subspaces. By the binomial tail bound and a union bound, with probability at least $1/2$ every rectangle occurs at most $C_d\sigma$ times, counting repetitions. Condition on this event just once. It includes the corresponding assertion for the reversed system by duality.

Suppose every such stream has a consistent $k$-tuple, and select one by any fixed rule. In the entire argument $F$ is a further subsequence, in original order, of random length $n\le k$. Extra randomness is allowed. Any specified tuple of length $n$ has probability at most $2\binom{N}{n}M^{-n}$ by the union bound over its possible locations. Thus

```math
 H(F)\ge d\sigma\,\mathbb E n
    +\mathbb E\left[n\log\frac{n}{C q\sigma}\right]-\log 2.
 \tag{1}
```

Use $0\log0=0$. The second term is always at least $-O(k)$ and is $\Omega(k\log\kappa)$ if $\mathbb E n\ge k/2$, by convexity. We will keep this last property through the iteration. No success event of an individual compression is imposed on the stream law.

## 2. Marking and the target for one step

A context is a random message of entropy at most $\Lambda$ from which one can recover $n$ and a set of at most $q^d e^\Delta$ possible flags at each slot. Initially take $\Lambda=0$, $\Delta=d\sigma$. Use deterministic bounds

```math
 D\ge 1+\Lambda/k+\Delta/\kappa,\qquad K=DY,\qquad P=K\lambda . \tag{2}
```

The [schedule in the proof](proof.md#1-parameters-exposure-and-qualification) has $K=o(\sigma)$ and $P=o(\sigma)$.

First form an internal history $\theta_0$ as in [OAI, marking and entropy budget](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/04-marking.tex#L36-L196). We give details since it is used with variable length. At each dual point $y$ maintain the span $V(y)$ of all previous expensive second points whose partners annihilate $y$. At a current flag $(a,b)$, consistency gives $a\perp V(b)$. Set $r=\dim V(b)\le d$, and let $Z_j$ consist of points at rank $j$. Choose $l\le r$ maximizing $|Z_l|$, breaking ties deterministically.

* Call the position popular if $b\subseteq V(y)$ on at least $|Z_l|/(16q)$ points of $Z_l$. Counting memberships gives $l\ge1$ and at most $32q^l$ possible $b$, each with at most $2q^{d-r}$ possible $a$.
* Otherwise, call it poor if $a\perp y$ on at most $|Z_l|/(8q)$ points there. Variance allows at most $C q^{d+1}/|Z_l|$ possible $a$, and there are at most $|Z_l|$ possible $b$. Mixing bounds the number of incident pairs by $Cq^d$.
* Otherwise mark it expensive and update the spans. At least $|Z_l|/(16q)$ points move from rank $l$ to $l+1$. The cumulative set of ranks at most $l$ therefore shrinks by a fraction at least $1/(16(d+1)q)$. These cumulative sets are nonincreasing, giving at most $Cq\sigma$ expensive positions in total.

Run the scan in both orientations. Record in $\theta_0$ the old context, both rank and type masks, and the $h$ flags expensive in either scan. Its entropy is at most $\Lambda+O(k)+(d\sigma+\Delta)\mathbb E h$. Here $h\le Cq\sigma$. Given this history all remaining slots have domains with log size at most $J=d\sigma+C$, since the history reconstructs both scans. For any history-determined subtuple $S$ of these slots,

```math
 \mathbb E\big[|S|J-H_{\theta_0}(F_S)\big]\le
 C(k+\Lambda+q\sigma\Delta)\le CkD.
 \tag{3}
```

A subscript on entropy denotes the conditional law at that history. For all remaining slots, subtract $H(F)-H(\theta_0)$ from $(\mathbb E n-\mathbb E h)J$ and use (1). For a subset use subadditivity on the complement. Conversely the same message followed by the remaining values gives

```math
 H(F)\le d\sigma\,\mathbb E n+CkD .
 \tag{4}
```

Classify remaining slots as follows. When poor in one or both scans, choose a poor orientation by fixed priority. Within that orientation the first and second domain sizes are at most

```math
 A_i=C_0 e^{(d+1)\sigma-u_i},\qquad
 B_i=C_0 e^{u_i}
 \tag{5}
```

where $u_i=\log |Z_l|$ clamped to $[\sigma,d\sigma]$. If popular in both scans with forward and backward ranks $r,r'$, the marginal bounds are $C_0q^{r'},C_0q^r$. Each first point has at most $2q^{d-r'}$ partners, and each second point at most $2q^{d-r}$. When $r+r'\le d+1$ use (5) with $u_i=r\sigma$ in the original orientation. Otherwise keep a **high** class per rank pair.

Normalize each orientation to the original time order by replacing $u_i$ with $(d+1)\sigma-u_i$ on any reciprocal slot that used a reversed scan. Split reciprocal slots by **integer** bands $|u_i-r\sigma|\le10K$ for $1\le r\le d$, and **open** bands $(r-1)\sigma+10K<u_i<r\sigma-10K$ between them. Use a separate class for each high pair. There are $O_d(1)$ classes.

## 3. Two passes and vector exposure

Within a class divide the slots in order into disjoint blocks of length $m=\lceil qK\lambda^4\rceil$, omitting the last incomplete block. Set $T=\lceil qK\lambda^2\rceil$. We first analyze a single pass and then couple two copies. If there are no full blocks use empty sums.

At each of $T$ rounds choose one unused index uniformly in every block, independently across blocks, then expose their values. We will use the history $\theta$ **before** one deterministic round and its fresh index set $E$, without exposing those fresh values. At fixed history and indices, for every still unexposed position $i$ of the blocks write

```math
 \delta_i=J-H_\theta(F_i),\quad
 I_i=I_\theta(F_i;F_{E\setminus\{i\}}),\quad
 I_{ij}=I_\theta(F_i;F_j).
```

The round can be chosen so that

```math
 \begin{aligned}
  \mathbb E\sum_i(1+\delta_i)&\le C kD,&
  \mathbb E\sum_i I_i&\le C kD/T,
  \\ \mathbb E\sum_{i\in E}(1+\delta_i)&\le C kD/m,&
  \mathbb E\sum_{i\in E} I_i&\le C kD/(mT).
 \end{aligned}
 \tag{6}
```

To see this, the joint deficit $|S|J-H_\theta(F_S)$ of the unexposed slots is nonincreasing in expectation under exposure, by the chain rule. It bounds both the sum of marginal deficits and the total correlation $\sum_i H_\theta(F_i)-H_\theta(F_S)$. The expected decrease of total correlation at a round, for fixed fresh indices, equals the total correlation of the exposed vector plus $\sum_{i\notin E} I_i$. For an index in a block, omit that block's representative entirely from the vector and denote the resulting information by $\widetilde I_i$. This is independent of the draw from its own block, equals $I_i$ when selected and is at most $I_i$ otherwise. Its selection probability is at most $C/m$. Thus in expectation the sum of $I_i$ over selected slots is at most $C/m$ times the sum over unselected slots, by comparing each to $\widetilde I_i$. Use (3) and telescope over the rounds, choosing one with small expected decrease. The same selection estimate for $\delta_i$ holds in every round. This proves (6), averaging also over $\theta_0$. The choice of round depends only on the law of the experiment.

Use the same chosen round $s$ in two passes. In each block take two disjoint ordered samples of $s-1$ indices and one common index among the rest, uniformly without replacement, independently across blocks. This is possible because $2T<m$. Each pass starts at $\theta_0$, reveals the first $s-1$ choices in that pass and uses the common fresh index as representative. Marginally it has precisely the law just analyzed. Every position is unexposed in at least one pass. An estimate made in one pass is always taken with that history only, even if the slot will eventually be assigned using both histories.

## 4. Endpoints, cores and a maximum over representatives

At slot $i$ let $p_i$ denote its conditional flag law. A joint atom is heavy if its mass exceeds $e^Kq^{-d}$. Its total heavy mass is at most $C(1+\delta_i)/K$. Indeed the negative part of $\log(p_i(F_i)q^d)$ has bounded expectation by the domain bound and integration of its exponential tail, so the positive part has expectation at most $\delta_i+O(1)$.

An endpoint is good if it has mass at least $e^{-K}$ divided by its marginal domain bound, and its conditional heavy mass is at most $.02$. In the high classes require also marginal mass at most $e^K/q^{r'}$ on the first side and $e^K/q^r$ on the second. The probability of a bad endpoint at a slot is at most

```math
 C\left(e^{-K}+(1+\delta_i)/K\right).
 \tag{7}
```

For the extra high-class restriction, use the partner counts to lower bound the first marginal entropy by $r'\sigma-\delta_i-O(1)$ and the second by $r\sigma-\delta_i-O(1)$. Apply the preceding positive-part argument to each marginal.

For reciprocal classes we also trim first atoms of mass greater than $e^{6K}/A_i$, and similarly on the second side. By (5) the overlarge first atoms and the opposite domain have size product at most $C q^{d+1}e^{-6K}$. Mixing bounds the number of such flags by $C q^d e^{-3K}$. Their total mass is bounded by the heavy mass plus $Ce^{-2K}$. Thus (7) still bounds all deletions so far.

### Cores

We use [OAI's core argument](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/04-marking.tex#L403-L540). Write the two flags at reciprocal slots $i<j$ of one class as $(a,b),(c,y)$. At good first endpoint $a$ let

```math
 V_i(a)=\bigcap\{z^\perp:\Pr_\theta(b\not\perp z\mid a)\le\rho\},
 \qquad \rho=.01/(d+1).
```

Define $U_j(y)$ dually from $c$ given $y$. Each core captures at least $.99$ of the corresponding conditional law, by taking a basis of at most $d+1$ tests. Moreover $a\perp V_i(a)$ and $y\perp U_j(y)$. At least $.97$ of the conditional mass is in the core and nonheavy. Each such atom on the first flag's second side has conditional mass at most $q^{-d}A_i e^{2K}$. Counting projective points in each core gives, with $b_0=3K+\log C_0$,

```math
 \dim V_i(a)\ge\left\lceil\frac{u_i-b_0}{\sigma}\right\rceil,\qquad
 \dim U_j(y)\ge\left\lceil d+1-\frac{u_j+b_0}{\sigma}\right\rceil.
```

Use the product of the two flag marginals. If, given good $a,y$, the chance of $c\not\perp b$ is at most $\rho^2$, then with probability at least $1-\rho$ the point $c$ is one of the tests defining $V_i(a)$. Each point of $V_i(a)$ is therefore a test for $U_j(y)$, so $U_j(y)\subseteq V_i(a)^\perp$. In an open band the dimensions sum to at least $d+2$, excluding this. In an integer band they sum to at least $d+1$, forcing equality and complementary spaces.

For an integer band let $c_{ij}$ be the probability under the **actual** joint law of good incident $a,y$ with complementary cores and $b\subseteq V_i(a)$, $c\subseteq U_j(y)$. Both flags then belong to the rectangle of $V_i(a)$. At fixed history, for each realized tuple and first index there are at most $C\sigma$ choices of the later index with this property. Consequently

```math
 \sum_{i\lt j}c_{ij}\le C k\sigma,\qquad
 \Pr_{\rm prod}(a,y\text{ good},\ a\perp y)
 \le C(I_{ij}+c_{ij}).
 \tag{8}
```

For the probability bound, use event transfer from Section 1 on the forbidden conflict $a\perp y,\ c\not\perp b$ to control the endpoint pairs with conditional conflict probability above $\rho^2$. On the others the charged event has conditional product probability at least $.98$, and event transfer applies again. The charges here are specified at $\theta$ before choosing the fresh indices.

### Open bands

For a good first endpoint $a$ of any unexposed $i$ define

```math
 g_i(a)=\max_{j\in E,\ j>i}\Pr_\theta(y_j\text{ good},\ a\perp y_j),
```

where $y_j$ denotes the second point at $j$ and an empty maximum is zero. Define the dual quantity at a good second endpoint using all earlier representatives. In either case

```math
 \mathbb E_\theta[\mathbf 1_{\rm good}g_i]\le C I_i .
 \tag{9}
```

Indeed, replace the joint law by the product of $F_i$ and the **entire vector** $`F_{E\setminus\{i\}}`$, leaving correlations within the vector intact. The probability of any forbidden conflict involving $i$ is at most $CI_i$ by event transfer. Given $a$, select an index attaining the maximum, depending only on $a$ and the fixed laws. At that index every good incident pair has conditional conflict probability greater than $\rho^2$ by the open-band dimension gap. This proves (9) and the reversed assertion. Summing a separate information cost for every pair would lose the number of blocks here.

Trim good endpoints for which this maximum exceeds $1/(q\lambda)$. Retention requires both endpoints to survive these trims and the joint atom to be nonheavy. In integer and high classes omit this last trim. By (6), (7), (9) the expected number of target slots with either endpoint removed, plus $m$ times the expected sum of removed probabilities over the representatives, is

```math
 O\left(k e^{-K}+kD/K+q\lambda kD/T\right)=O(k/Y).
 \tag{10}
```

## 5. Sparse supports on open bands

Use a representative with retained mass at least $.9$ in the given pass.

At each usable earlier representative $i$ take its first marginal restricted to retained points and normalized. Its atom bound is $2e^{6K}/A_i$. There is a subset $S_i$ of these points of size at least $c A_i e^{-7K}$ such that every second point whose hit probability into the **unnormalized good** marginal is at most $1/(q\lambda)$ has at most $C|S_i|/(q\lambda)$ neighbors in $S_i$. To see this, include points independently with probabilities $a_0$ times their normalized masses, $a_0=A_i e^{-7K}/4$. The expected size is $a_0$. The expected number of neighbors at any indicated opposite point is at most $2a_0/(q\lambda)$. By the open-band margins in (5),

```math
 a_0/q\ge c e^{3K},\qquad e^{3K}/\lambda\gg\sigma .
```

Thus binomial-type concentration and a union bound over $O(q^d)$ points suffice. Fix any such subset with size also at most twice its expectation, which holds with probability tending to one. Use the same upper bound in the dual construction. Similarly take $T_j$ on the second side of each later representative $j$, with $|T_j|\ge c B_j e^{-7K}$.

Every retained actual first endpoint before $j$ is sparse into $T_j$, in the sense of at most $C/(q\lambda)$ incidence fraction. The same holds for every retained second endpoint after $i$ into $S_i$. This follows from the maximum trim, including when the endpoint is itself in another representative support. Consequently for **any** earlier representative $i$ preceding a later representative $j$ we have $|S_i||T_j|\le Cq^{d+1}$ by mixing. The same support construction may be made on **both sides of every usable representative**, so for any representatives $i<j$ in these blocks

```math
 u_j\le u_i+C_1 K .
 \tag{11}
```
