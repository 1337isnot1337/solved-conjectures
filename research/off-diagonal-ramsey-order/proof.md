# Off-diagonal Ramsey numbers within a power of the iterated logarithm

## Result and scope

**Theorem (proposed).** For each fixed integer $d\ge3$ there is a constant $c_d>0$ such that for all sufficiently large $t$,

```math
 r(d+1,t)\ \ge
 \ c_d\frac{t^d}{(\log t)^{d-1}(\log\log t)^{2d}}.
```

This is partial progress on [the constant-factor question](https://github.com/1337isnot1337/solved-conjectures/issues/1531). The conjectured order would omit the last factor in the denominator. All logarithms are natural. Dimensions of subspaces are vector dimensions.

We use the flag graph, the marking and entropy method and the geometric encoding machinery of [OpenAI, Sections 2–6](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf) (OAI), including Bradač's earlier construction and marking argument. The [sparse-pair lemma](sparse-pairs.md) changes the sampling estimate in that argument. The other changes are in the extraction and iteration. We keep a variable length, use two shifted partitions of **each** class, and measure dependence on a **vector** of representatives. A maximum over that vector controls the loss at all ancestor tests in a balanced tree. The proof below makes no uniformity assumption on the constants in OAI's final theorem.

## 1. Stream, occupancy and entropy

Let $q$ tend to infinity through primes. Write $\sigma=\log q$, $Y=\log\sigma$. Work along any sequence with $\lambda\to\infty$, $\lambda\le\log Y$, and set

```math
 \kappa=Y^2\lambda^8,\qquad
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
 D=1+\Lambda/k+\Delta/\kappa,\qquad
 1\le D\le C_*\sigma/\kappa,\qquad
 K=DY,\qquad P=K\lambda,
```

with $`C_*`$ a fixed sufficiently large constant. In particular $K=o(\sigma)$, and the range of the sparse-pair lemma holds.

We will construct a subsequence $F'$ with a **new** context, recoverable without the old one. Uniformly over the input law the bounds will be

```math
 \mathbb E(n-|F'|)\le Ck/Y,\qquad
 \Delta'\le CK,\qquad
 \Lambda'\le Ck+o(kD).
 \tag{2}
```

Here and below constants can depend on $d$ and $`C_*`$. The little-oh terms are uniform in the stage and are taken along the given sequence of $\lambda$.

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

Split the slots of (5), called reciprocal, by orientation and by **integer** bands $|u_i-r\sigma|\le10K$ or **open** bands $(r-1)\sigma+10K<u_i<r\sigma-10K$. These are only $O_d(1)$ classes in all. Work in the selected orientation within each class, restoring the original order and endpoint labels at output.

## 3. Two passes and vector exposure

Every class uses two passes. A pass partitions its ordered positions into disjoint full windows of length $m$, omitting incomplete windows. The second pass shifts this grid by $m/2$. The middle half of each window consists of targets. The first and last quarters are guards. Across passes the target sets partition all but $O(m)$ positions, with no overlap. The history in each pass **restarts** at $\theta_0$. Exposing a guard for the calculation in one pass does not delete it from the other.

Use the following scales, rounding $m$ down to a multiple of four and $T$ to an integer.

| Class | $m$ | $T$ |
| --- | --- | --- |
| Open | $qD Y^2\lambda^4$ | $qD Y^2\lambda^3$ |
| Integer | $k/Y$ | $qD Y^2\lambda^3$ |
| High | $k/Y$ | $qD Y^3\lambda^2$ |

In every case $m=O(k/Y)$, $T=o(m)$. In particular for open classes $m/k=O(D/(\sigma\lambda^4))$. If there are no full windows take empty sums and no samples.

At each of $T$ rounds choose one unused index uniformly in every guard, independently across guards, then expose their values. We will use the history $\theta$ **before** one deterministic round and its fresh index set $E$, without exposing those fresh values. At fixed history and indices, for every still unexposed position $i$ of the windows write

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

To see this, the joint deficit $|S|J-H_\theta(F_S)$ of the unexposed slots is nonincreasing in expectation under exposure, by the chain rule. It bounds both the sum of marginal deficits and the total correlation $\sum_i H_\theta(F_i)-H_\theta(F_S)$. The expected decrease of total correlation at a round, for fixed fresh indices, equals the total correlation of the exposed vector plus $\sum_{i\notin E} I_i$. For an index in a guard, omit that guard's representative entirely from the vector and denote the resulting information by $\widetilde I_i$. This is independent of the draw from its own guard, equals $I_i$ when selected and is at most $I_i$ otherwise. Its selection probability is at most $C/m$. Thus in expectation the sum of $I_i$ over selected slots is at most $C/m$ times the sum over unselected slots, by comparing each to $\widetilde I_i$. Use (3) and telescope over the rounds, choosing one with small expected decrease. The same selection estimate for $\delta_i$ holds in every round. This proves (6), averaging also over $\theta_0$. The choice of round depends only on the law of the experiment.

Throughout the rest of the proof, the actual remaining tuple has its original conditional law given $\theta,E$. The auxiliary random rows and sets are drawn independently of that tuple at this history, even when their laws depend on the history. No index choice uses a fresh flag value.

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

Indeed, replace the joint law by the product of $F_i$ and the **entire vector** $`F_{E\setminus\{i\}}`$, leaving correlations within the vector intact. The probability of any forbidden conflict involving $i$ is at most $CI_i$ by event transfer. Given $a$, select an index attaining the maximum, depending only on $a$ and the fixed laws. At that index every good incident pair has conditional conflict probability greater than $\rho^2$ by the open-band dimension gap. This proves (9) and the reversed assertion. Summing a separate information cost for every pair would lose the number of windows here.

Trim good endpoints for which this maximum exceeds $1/(q\lambda)$. Call the remaining endpoints retained, including all previous trims. In integer and high classes omit this last trim. By (6), (7), (9) the expected number of target slots with either endpoint removed, plus $m$ times the expected sum of removed probabilities over the representatives, is

```math
 O\left(k e^{-K}+kD/K+q\lambda kD/T\right)=O(k/Y).
 \tag{10}
```

A representative is usable if the probability that both endpoints are retained is at least $.9$. Discard windows with unusable representatives at expected cost $O(k/Y)$ by (10).

## 5. Open bands and a balanced tree

At each usable earlier guard representative $i$ take its first marginal restricted to retained points and normalized. Its atom bound is $2e^{6K}/A_i$. There is a subset $S_i$ of these points of size at least $c A_i e^{-7K}$ such that every second point whose hit probability into the **unnormalized good** marginal is at most $1/(q\lambda)$ has at most $C|S_i|/(q\lambda)$ neighbors in $S_i$. To see this, include points independently with probabilities $a_0$ times their normalized masses, $a_0=A_i e^{-7K}/4$. The expected size is $a_0$. The expected number of neighbors at any indicated opposite point is at most $2a_0/(q\lambda)$. By the open-band margins in (5),

```math
 a_0/q\ge c e^{3K},\qquad e^{3K}/\lambda\gg\sigma .
```

Thus binomial-type concentration and a union bound over $O(q^d)$ points suffice. Fix any such subset. Similarly take $T_j$ on the second side of each later guard representative $j$, with $|T_j|\ge c B_j e^{-7K}$.

Every retained actual first endpoint before $j$ is sparse into $T_j$, in the sense of at most $C/(q\lambda)$ incidence fraction. The same holds for every retained second endpoint after $i$ into $S_i$. This follows from the maximum trim, including when the endpoint is itself in another representative support. Consequently for **any** earlier-guard representative $i$ preceding a later-guard representative $j$ we have $|S_i||T_j|\le Cq^{d+1}$ by mixing. The same support construction may be made on **both sides of every usable representative**, so for any representatives $i<j$ in these windows

```math
 u_j\le u_i+C_1 K .
 \tag{11}
```

Write $i,j$ for the two representatives of one window. Discard windows with $u_i-u_j>(C_1+1)K$. The early values of the discarded windows decrease successively by at least $K$, by (11) between the last representative of one and the first of the next. Thus at most $O(\sigma/K)$ windows are discarded, losing

```math
 O(m\sigma/K)=O(k/Y)
```

positions. At each surviving window the corresponding support product is at least $q^{d+1}e^{-O(K)}$. We use (11) only across windows of the same pass.

### Encoding

Arrange the $w$ surviving windows in a balanced binary search tree by their order, splitting at the median recursively. At a node let $U,V$ be the two domains received from its ancestors, initially both full. Intersect the node's original $S_i,T_j$ with these domains. Abort this pass if either loses more than $.1$ of its original size. Apply the [sparse-pair lemma](sparse-pairs.md) to the intersections, using a fresh public table. They still have the required product and sparsity. Use its two output domains $U',V'$ for the node's targets. Pass $U',V$ to the earlier subtree and $U,V'$ to the later subtree. An empty tree needs no data.

To bound the chance of abort, fix the history, indices and the original supports. For a point of a descendant support, each ancestor test imposed on that side concerns an opposite representative in the correct temporal direction. The original pointwise sparsity still holds up to a constant into any intersection at which the test is run. Thus at a reached test the conditional chance of excluding this point is at most $\sigma^{-100}$, by the sparse-pair lemma. This argument bounds the probability of rejection at that test and reaching it jointly. There is no conditioning on any **subsequent** success. Sum along the path, average over each original support, and apply Markov's inequality and a union bound over the at most

```math
 w\le Ck/m\le C\sigma\lambda^4/D\le\sigma^2
```

nodes. Including table failures, abort probability is $O(\sigma^{-90})$. An abort sends a failure symbol and keeps no targets from this pass. The identical path argument including the node itself applies to each retained target endpoint, since the tables are independent of actual unexposed flags at the fixed history. Expected extra loss is $O(k/Y)$.

The two cap sizes at a node have product at most $q^{d+1}e^{O(K)}$. Mixing gives at most $q^d e^{O(K)}$ incident pairs, our new domain at every surviving target of this window.

### Summing the lengths

For domains $U,V$ let $G=[\log(|U||V|/q^{d+1})]_+$. Write $S,T$ for the two intersections at a node. Its cost is at most $CqP(G+K)$ since $\log(|U|/|S|)+\log(|V|/|T|)\le G+O(K)$. The sum of its two child potentials is at most

```math
 \log\frac{|V|}{|T|}+\log\frac{|U|}{|S|}+O(1)
 \le G+O(K),
```

using the two separate cap bounds. At depth $v$ the sum is at most $O(\sigma+2^v K)$. Therefore the whole description costs

```math
 O\big(qP(\sigma Y+wK)\big)=o(kD).
 \tag{12}
```

Indeed the height is $O(Y)$ and $2^{\rm height}=O(w)$ for a median tree. The two ratios to $kD$ are $O(\lambda^{-7})$ and $O(\lambda^{-3})$. A failed pass does not send its attempted descriptions.

## 6. Integer bands

Use only the first marginal of the early representative $i$ and the second of the late one $j$, restricted to retained endpoints and normalized as above. A probability law with atoms at most $1/a$ for integer $a$ is a mixture of uniform laws on $a$-element subsets. Indeed after scaling by $a$ the polytope has coordinates in $[0,1]$ summing to $a$, and any nonintegral vertex would admit opposite perturbations of two fractional coordinates. Choose sizes $\lfloor A_i e^{-6K}/4\rfloor$ and $\lfloor B_j e^{-6K}/4\rfloor$, both tending to infinity. Their product is at least $q^{d+1}e^{-O(K)}$ by the common integer band.

Discard a window when $q(I_{ij}+c_{ij})>\lambda^{-2}$. The expected cost is at most

```math
 Cmq\lambda^2\,\mathbb E\sum_{\rm windows}(I_{ij}+c_{ij})
 \le Cq\lambda^2\big(kD/T+k\sigma/m\big)=O(k/Y).
 \tag{13}
```

Indeed $I_{ij}\le I_i$ for the fresh pair. The charges are fixed before the draws and each pair of opposite guard indices in a window is selected with probability $O(1/m^2)$. Use (6), (8) and $D\ge1$.

On a remaining window independently draw subsets from the two mixtures. The expected incidence density is at most $C(I_{ij}+c_{ij})$ by (8) and normalization. Condition the draws on density at most $1/(q\lambda)$, which has probability at least $1/2$ for large $q$. Use the sparse-pair lemma directly on the two full ambient domains. Cost over all $O(Y)$ windows is $O(YqP\sigma)=o(kD)$. The output flag cap follows by mixing as before.

For any middle target $v$, the expected probability of rejection of its retained first endpoint by a produced test is at most $Cq(I_{vj}+c_{vj})$. Indeed use the lemma's linear pointwise bound, remove the conditioning on density at cost at most two, average the uniform law on the second support back to its trimmed marginal, then use (8). The dual bound uses $i,v$. Sum the information terms by $I_{vj},I_{iv}\le I_v$ and (6). For the charges only a **single** guard index has to be selected, with probability $O(1/m)$ for each fixed target. Thus the expected extra loss is at most

```math
 Cq\big(kD/T+k\sigma/m\big)+O(k e^{-cq})=O(k/Y).
```

Any failure of a table discards its window. No conditioning on the stream or on actual target values was needed.

## 7. High classes

We use the two independent rows of [OAI's high-rank argument](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/05-compression.tex#L162-L331), with length $h_0=\lceil qY\rceil$. At a usable early representative draw each row from its conditional marginal restricted to both endpoints good. Send the raw rows. Their combined cost over $O(Y)$ windows is $O(qY^2\sigma)=o(kD)$. Each sampled marginal has atom bounds $C e^K/q^{r'}$ and $C e^K/q^r$ on sets of sizes at most $Cq^{r'}$ and $Cq^r$.

For a second point $y$, span $y$ and all second endpoints of first-row flags whose first point annihilates $y$, obtaining $V_y$. Admit $(c,y)$ if

```math
 \dim V_y=r,\qquad c\perp V_y,\qquad
 \#\{(a,b)\text{ in row two}: b\subseteq V_y\}\ge .1h_0/q.
```

Weighted variance gives first-point hit probability at least $.4/q$ except on $O(q^{d+1-r'}e^K)$ values of $y$. These exceptions have mass $O(q^{d+1-r-r'}e^{2K})=q^{-1+o(1)}$ or smaller at a good target. While rank is below $r$ the probability that a sampled second endpoint is in the span is $O(e^K/q^2)$. Splitting the first row into a fixed number of pieces therefore gives rank at least $r$ with failure probability $O(e^{-cY})$. The second row has at least $.1h_0/q$ hits on $y$ with the same error bound.

For target $v$, the probability of any conflict in these auxiliary rows with its actual flag is at most $C h_0 I_v$, by event transfer, the constant conditioning factor, and a union bound. The sum of these errors in expectation is $O(h_0 kD/T)=O(k/Y)$. Without conflict the combined span formed with hits of both rows is annihilated by $c$. For fixed rows, the event that this happens at rank greater than $r$ has probability at most the heavy mass of the target plus $Ce^K/q$. Indeed there are $O(q^r)$ possible target second points and for each at most $2q^{d-r-1}$ annihilators in this case, none if $r=d$. The target law was left unchanged when sampling the rows. Thus outside the listed errors both spans have exactly rank $r$ and coincide, proving coverage.

For size, fix the first row and at rank $r$ write $a_y=q\Pr(b\subseteq V_y)$ under the source law. For $a_y\ge u>0$ the second support has relative density at least $cu e^{-K}$ in the projective space of $V_y$. By the [rich subspace union estimate of OAI](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/05-compression.tex#L70-L162) the number of such $y$ is at most $Cq^r(Ce^K/u)^{d+1}$ for $0<u\le u_0$ with $u_0$ fixed small. Use this bound directly at $u_0$. On each dyad $u\le a_y<2u$ below it, the second-row test passes with probability at most $(C u)^{.1h_0/q}$. For $Cu_0\le1/2$ these contributions form a summable geometric bound, since $.1h_0/q\ge d+2$ eventually. Values $a_y=0$ never pass. Hence the expected count is at most $q^r e^{O(K)}$, and each point has at most $2q^{d-r}$ possible first endpoints. Discard a window if its decoded flag domain exceeds $q^d e^{C K}$ with a sufficiently large fixed $C$. Markov's inequality bounds the extra failure probability by $e^{-K}$.

## 8. Assembling and iterating

The new context records the old length, constant-alphabet class and survival masks, and window availability, with $O(k)$ bits total. The masks recover both grids within each class and the order of all surviving targets. For open windows specify those forming the tree. For each class and pass include the indicated descriptions. Row indices use the stated length bounds, with size and boundary information if needed. More explicitly, there are at most $O_d(\sigma^2)$ nodes and windows, and each uses at most $q\sigma^{O(1)}$ bits. Lengths and subset cardinalities for decoding can therefore be sent in $O_d(\sigma^3)$ bits altogether. The full layout requires no old history, exposure data, hidden supports or conditional laws. We can fix the public random tables by averaging the total expected loss. Equivalently one can also fix all auxiliary random seeds as functions of the finite histories using the same averaging. Each retained flag belongs to the specified domain, with reverse orientations undone.

In addition to the losses bounded in Sections 4–7, at most $Cq\sigma$ slots were expensive, and the two grids miss at most $O_d(k/Y)$ slots near their ends. Summing the bounds across the fixed number of passes proves (2). Entropy of a bounded length binary message is bounded by its maximum length plus one in bits, and conversion to nats is harmless.

Thus for constants $C_2$ and $0<\epsilon(q)=o(1)$, uniformly for all the steps,

```math
 D'\le C_2+\epsilon(q)D.
```

Here $K/\kappa=D/(Y\lambda^8)$ and the description costs divided by $kD$ tend to zero. Starting at $1+d\sigma/\kappa$, the prescribed range is invariant for large $q$. In at most $1+\lceil 2Y/\log(1/\epsilon(q))\rceil=o(Y)$ steps we get $D=O(1)$, and the cumulative expected loss is $o(k)$. Apply (4) at this point. It contradicts (1), since $\mathbb E n\ge k/2$ and $\log\kappa\to\infty$. Therefore some stream has independence number less than $k$.

To remove $\lambda$, let $L(q)$ be the minimum independence number over the streams of length $N$, divided by $q\sigma Y^2$. If $L(q)$ were unbounded there would be a prime subsequence with $L(q)\to\infty$. Along it take $\lambda=\min(\log Y,L(q)^{1/16})$. The preceding argument gives $L(q)\le\lambda^8\le\sqrt{L(q)}$ for large $q$, a contradiction. Hence $L(q)=O_d(1)$.

Finally, for sufficiently small fixed $c>0$ take a prime between $x$ and $2x$, with $`x=ct/(\log t\,(\log\log t)^2)`$. Then the minimum independence number is less than $t$ and $N\gg_d t^d/((\log t)^{d-1}(\log\log t)^{2d})$. This proves the proposed bound.
