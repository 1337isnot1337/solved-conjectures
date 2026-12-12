# The independence number of long ordered flag streams

**Proposed refinement for [#1531](https://github.com/1337isnot1337/solved-conjectures/issues/1531), 12 December 2026.** Write $\sigma=\log q$, $Y=\log\sigma$, with $q$ prime. Fix $d\ge3$. For $N$ ordered incident flags of $\mathrm{PG}(d,q)$ form [Bradač's graph](https://arxiv.org/abs/2605.28793v3), joining $i<j$ when $a_i\perp b_j$ but $a_j\not\perp b_i$. It is $K_{d+1}$-free. Write $A_d(q,N)$ for the smallest possible independence number over all such streams, allowing repetitions.

**Theorem.** Uniformly for $N\ge q^d\sqrt\sigma$,

```math
 A_d(q,N)=\Theta_d\left(q\sigma Y+\frac{N}{q^{d-1}}\right).
 \tag{1}
```

The same bounds hold with probability tending to one for the uniform independent flag stream. The [lower bound](flag-obstruction.md) holds even for prime powers and arbitrary streams in this length range. The upper bound below uses prime fields.

**Corollary.** For fixed $s=d+1\ge4$ and sufficiently large $t$,

```math
 r(s,t)\ge c_s\frac{t^{s-1}}{(\log t\,\log\log t)^{s-2}}.
 \tag{2}
```

This gains a factor of $\log\log t$ over [the previous estimate](all-cliques.md). For $s=4$ the new denominator is $(\log t)^2(\log\log t)^2$. The conjectured constant-factor order for general graphs is still open here. In particular, (1) only limits the specified ordered construction in its given range.

## 1. Increasing the sample

We prove the upper bound by giving all changes to [the earlier argument](all-cliques.md). The proof uses [the same sources](sources.md) and [the same entropy and geometric estimates](all-review.md), except for the rectangle charge. We remove it entirely.

Take

```math
 N_0=\lfloor q^d\sigma Y\rfloor,\qquad
 \lambda\to\infty,\quad \lambda\le\log Y,\quad
 \kappa=Y\lambda^{12},\qquad k=\lfloor q\sigma\kappa\rfloor .
```

Suppose along such a sequence a stream of length $N_0$ has a consistent $k$-tuple with probability at least $e^{-k}$. Condition on this event and choose such a tuple. We impose no occupancy condition on any rectangle. For any subsequently selected subsequence $F$ of length $n\le k$, a specified value of length $n$ has probability at most

```math
 e^k\binom{N_0}{n}(Q_d Q_{d-1})^{-n},\qquad Q_j=\sum_{i=0}^j q^i .
```

This uses only the union bound over locations and permits extra randomness in selecting the subsequence. Thus the entropy lower bound becomes

```math
 H(F)\ge d\sigma\,\mathbb E n+
 \mathbb E\left[n\log\frac{n}{C q\sigma Y}\right]-k .
 \tag{3}
```

The terms after the baseline are at least $-O(k)$ in general and $\Omega(k\log\lambda)$ when $\mathbb E n\ge k/2$, by convexity and $\kappa/Y=\lambda^{12}$. These are precisely the two uses of the entropy surplus. The [marking calculation](proof.md#2-marking-and-the-target-for-one-step) still charges at most $Cq\sigma$ expensive positions deterministically. All parameters $D,K,P,m,T$ of [the preceding schedule](all-cliques.md#1-parameters-exposure-and-qualification) are unchanged. In particular $K=o(\sigma)$ uniformly. The two passes with a shared representative, the open-band argument, the integer extremes and the high-rank tests all work without the old rectangle occupancy bound. The middle integer bands did use it, to select a pair with small charge.

## 2. Separating the two core labels

Work at one middle integer band $2\le r\le d-1$. Choose the earliest and latest usable representatives $i<j$, dropping their blocks and using only strictly intervening blocks. If there are at most two usable blocks drop them all. This costs at most $2m$ beyond the unusable blocks. Use the same representatives for both passes, but perform the next operation in each pass separately.

Fix a pass history. Use the original conditional laws $p_i,p_j$ on flags $(a,b),(c,y)$, and the normalized retained laws $\nu_i,\nu_j$ of [the previous proof](all-cliques.md#1-parameters-exposure-and-qualification). Use the [cores](proof.md#cores) from the original laws. Put a label on each good selected endpoint,

```math
 L_i(a)=V_i(a),\qquad L_j(y)=U_j(y)^\perp .
```

They are subspaces of the same dual vector space. For each label $L$, the mass with this label in either retained marginal is at most $C e^K/q$. Indeed given a good $a$, at least $.97$ of the original conditional mass is in its core and nonheavy. If $L_i(a)=L$, all those flags lie in the rectangle $a\perp L,\ b\subseteq L$. It contains at most $4q^{d-1}$ flags, and each nonheavy joint atom is at most $q^{-d}e^K$. Sum over the indicated $a$ and use domination by a constant times the original law. The argument for $y$ is the dual one.

There is consequently a partition of labels into red and blue for which at least one third of $\nu_i^A$ has red label and at least one third of $\nu_j^B$ has blue label. For independent fair colors each required mass has mean $1/2$ and variance at most $C e^K/q=o(1)$. Let $\alpha,\beta$ be the respective restricted and renormalized marginals.

If $a\perp y$ across these two supports, the conditional probability of $c\not\perp b$ in the original product law given $a,y$ is greater than $\rho^2$, with $\rho=.01/(d+1)$. Otherwise the core argument forces $U_j(y)\subseteq V_i(a)^\perp$. Their dimension lower bounds are $d+1-r,r$ respectively, so the labels agree, impossible. Consistency in the actual law and [event transfer](proof.md#1-stream-occupancy-and-entropy) now give

```math
 \Pr_{\alpha\times\beta}(a\perp y)
 \le C_d\Pr_{p_i\times p_j}(a\perp y,\ c\not\perp b)
 \le C_d I_{ij}\le C_d/(q\lambda^2).
 \tag{4}
```

Here $I_{ij}$ is bounded by the information against the entire fresh vector omitting $i$, and usability bounds that information. We only use (4) at histories satisfying the deterministic usability conditions. We never condition the laws used in that estimate on the selection in the other pass. The partition is an encoder device and need not be transmitted.

Use $\alpha,\beta$ for the [middle-band support selection](all-cliques.md#small-hit-probabilities). Their atom bounds increase by at most three. Include independently with probabilities equal to their masses times $q^{d+1-r}e^{-C_5K}$ and $q^r e^{-C_5K}$, respectively, with $C_5$ sufficiently large. Both expected sizes are at least $q^{2-o(1)}$. Some realization has sizes within a factor $1.1$ of their expectations and incidence fraction at most $C/(q\lambda)$, by concentration and Markov using (4). We can simultaneously require every point that had hit probability at most $c_0/q$ under the corresponding **full retained** marginal to have incidence fraction at most $10c_0/q$ into the sampled support. The restricted hit probability was at most $3c_0/q$, so a binomial-type tail pays for the ambient union.

Choose $c_0$ small enough for the subsequent fixed-fraction validations with the new constant ten. Thus both sparse caps together still cost $O(qP\sigma)$, have at most $q^d e^{O(K)}$ incident pairs, and reject the indicated target points with probability at most $\sigma^{-100}$. If the actual target has a larger hit probability on either side, use [the previously proved rectangle list](all-cliques.md#a-list-for-large-hit-probabilities) with the **full retained** law on that side. The list bound uses the size of a rectangle and the nonheavy atom bound, with no assumption on the number of actual visits to it. This finishes the replacement of the middle-band argument.

## 3. Consequences

Each step has the [same description cost](all-cliques.md#6-finishing-the-iteration), and all expected losses are $O(k/Y)$ per step, since $m=O(k/Y)$ and the earlier search among many final blocks has disappeared. In $o(Y)$ steps we reach $\mathbb E n\ge k/2$ and $`H(F)\le d\sigma\,\mathbb E n+O(k)`$. This contradicts (3).

Consequently for some constant $C_d$ the chance of an independent set of size at least $C_d q\sigma Y$ at length $N_0$ is at most $e^{-q\sigma Y}$ for all large primes. Otherwise take a subsequence on which the chance exceeds that threshold at multiples $A(q)\to\infty$ and set $\lambda=\min(\log Y,A(q)^{1/24})$. Such an event supplies a $k$-tuple with probability at least $e^{-k}$, contradicting the previous paragraph.

Shorter streams can be extended by independent draws. For longer streams split into $\lceil N/N_0\rceil$ blocks and pad the last one independently. The independence number of the whole stream is bounded by the sum of the block independence numbers. The expected sum of excesses over $C_d q\sigma Y$ is at most $\lceil N/N_0\rceil N_0e^{-q\sigma Y}$. Markov gives the claimed upper bound with probability tending to one uniformly in $N$. Together with [the deterministic lower bound](flag-obstruction.md) this proves (1).

Choose a prime between $x$ and $2x$ with $`x=c'_d t/(\log t\,\log\log t)`$ and $c'_d$ sufficiently small. A length-$`N_0`$ stream with independence number less than $t$ gives (2). Conversely, in the range $N\ge q^d\sqrt{\log q}$, (1) forces $`q\log q\,\log\log q=O_d(t)`$ and $N=O_d(t q^{d-1})$ whenever the independence number is less than $t$. Substitution gives $`N=O_d(t^d/(\log t\,\log\log t)^{d-1})`$. Thus varying the length within that range and choosing the flags and order arbitrarily cannot improve (2) by an unbounded factor. The [field size argument](field-sizes.md) removes the length restriction from this optimality statement over prime fields. See the [review and checks](flag-review.md).
