# A sharp finite comparison for sampling a clique

OpenAI Codex and Cinna Davis, 26 December 2026

Consider the independent-label graphon sample with color kernel $P$ in the [sampling theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sampling.md). Let $m_t$ be the smallest sample size at which the probability of a $t$-clique is at least $1/2$, with $m_t=+\infty$ if there is no such size. We give a deterministic estimate of $m_t$ to within a logarithmic factor, for every kernel and every $t\ge2$. The logarithm is necessary even for zero-one kernels. See [source comparisons](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sampling-sources.md) for the finite spread theorem and earlier threshold work.

## A normalized parameter

As in [the threshold formulas](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/clique-thresholds.md), let $\lambda$ be Lebesgue measure, write $\pi_I(x_I)=\prod_{i<j\ \mathrm{in}\ I}P(x_i,x_j)$ and $(t)_s=t!/(t-s)!$. Define $\beta_t$ as the infimum of the numbers $B>0$ for which a probability measure $\mu$ on $[0,1]^t$ satisfies
```math
 (t)_s\mu_I\le B^s\pi_I\lambda^s
 \qquad(\varnothing\ne I\subseteq[t],\ s=|I|).
```
An empty infimum means infinity. We may symmetrize the measure. In particular $\beta_t\ge t$ by the one-coordinate constraint. Since $(t/e)^s\le(t)_s\le t^s$ by the geometric mean of the largest $s$ factors of $t!$, the earlier parameter satisfies
```math
 (t/e)\rho_t\le\beta_t\le t\rho_t.
```
Here $e$ is the base of natural logarithms.

**Theorem.** There is an absolute constant $C$ such that
```math
 \tfrac12\beta_t\ \le\ m_t\ \le\ C\beta_t\log t .
```

The proof identifies $\beta_t$ as a limit of finite spread parameters and then applies the theorem of Frankston, Kahn, Narayanan and Park. Their logarithmic factor accounts exactly for the worst possible discrepancy here.

For the lower bound, if a sample of order $n$ succeeds with probability $p>0$, choose any witnessing clique on success, then order its vertices uniformly at random. For any specified $s$ slots, the conditional probability, given the graph, all labels and the chosen clique, of assigning specified distinct indices to the slots is at most $1/(t)_s$. Such indices must already form a clique. For any measurable restriction on their labels, sum over at most $n^s$ assignments and divide by $p$. Thus the conditional label law satisfies the display with $B=n/p$. This proves the lower bound, including the case of infinite $\beta_t$.

## Sampling and spread

Let $G_M$ denote the sampled graph on the first $M$ labels, coupled across $M$. Write $q_M$ for the smallest $q$ for which some probability distribution on its unordered $t$-cliques satisfies
```math
 \Pr(S\subseteq K)\le q^{|S|}\qquad(S\subseteq[M],\ S\ne\varnothing),
```
where $K$ has this distribution. In a finite host this is the established measure form of spread. Set $q_M=+\infty$ if there is no clique. For fixed $P,t$, almost surely
```math
 \lim_{M\to\infty} Mq_M=\beta_t .
```

First suppose a subsequence gives a finite limit $D$ of $Mq_M$. On each such graph choose an optimal distribution, uniformly order the chosen clique, and take the resulting measure on label tuples, with the sampled labels fixed. Pass to a weakly convergent subsequence on the compact cube. For $s$ specified slots the marginal is dominated by
```math
 \frac{(Mq_M)^s}{(t)_s}\cdot
 \frac1{M^s}\sum_{\sigma:[s]\hookrightarrow[M]}
 \mathbf 1_{\{\sigma\ \mathrm{is\ a\ clique}\}}\delta_{X_\sigma}.
```
Almost surely the empirical measure after the first factor tends weakly to $\pi_{[s]}\lambda^s$. Indeed for any continuous test function the sum divided by $M^s$ has the correct limiting expectation and variance $O(1/M)$ by independence on disjoint images. Use square indices, monotonicity of the unnormalized sums for nonnegative tests to interpolate, and a countable uniformly dense set of such tests. This event works for every subsequence. Domination passes to the limit by integration against nonnegative continuous functions. The limiting tuple law is therefore admissible for $D$, proving the liminf bound.

Conversely fix admissible $B$ and a symmetric density $f$ of its measure. For an injection $\sigma$ of the $t$ slots give its image the weight
```math
 W_\sigma=\mathbf 1_{\{\sigma\ \mathrm{is\ a\ clique}\}}
 \frac{f(X_\sigma)}{\pi_{[t]}(X_\sigma)},
```
taken as zero on zero denominators. The full constraint gives $0\le W_\sigma\le B^t/t!$ almost surely. Its expectation is one. Sum over ordered injections, adding weights for coincident images. The total is $(1+o(1))(M)_t$ almost surely, by the same disjoint-image argument.

Fix an ordered list of $s$ distinct indices and fix those indices as the images of the first $s$ slots. Average $W_\sigma$ over its $(M-s)_{t-s}$ extensions. Conditional on the labels and internal edge outcomes at the fixed indices, the conditional mean of this average is zero unless the fixed indices form a clique. On that event it is almost surely
```math
 \frac{f_{[s]}(X_1',\ldots,X_s')}{\pi_{[s]}(X_1',\ldots,X_s')}
 \le\frac{B^s}{(t)_s},
```
where $X_i'$ are the fixed labels and $f_{[s]}$ is their slot marginal density. Integrating over the free labels and their edge trials cancels exactly the other factors. Values where some required probability vanishes cause no problem since $f$ vanishes there almost everywhere.

For fixed $t$ this upper bound holds up to $o(1)$ for the actual average, **simultaneously** for all lists, almost surely. For $s=t$ the bound is immediate. Otherwise expose one independent block per remaining vertex consisting of its label and all independent edge uniforms assigned to it. Assign edges to the fixed indices to their free endpoint, and each free-free edge to the endpoint of larger index. Changing a block affects only extensions using that vertex, a fraction $(t-s)/(M-s)$. Hence the bounded differences inequality gives conditional probability at most $\exp(-cM)$ for exceeding the conditional mean by any fixed positive amount, where $c$ may depend on $B,t$ and that amount. Use a union bound over at most $tM^t$ lists, Borel–Cantelli and countably many tolerances. The density ratio may be clipped to its almost sure bound everywhere before applying the inequality.

Normalize the total weight to probability. For a given $s$-set of indices there are $(t)_s$ placements into slots, equivalent by symmetry. Its probability of inclusion is at most
```math
 \frac{(t)_s(M-s)_{t-s}}{(1+o(1))(M)_t}
 \left(\frac{B^s}{(t)_s}+o(1)\right)
 = \frac{B^s+o(1)}{(M)_s}.
```
This proves $\limsup Mq_M\le B$. Take a countable sequence of admissible $B$ approaching the infimum.

## Passing back to a small sample

[Frankston, Kahn, Narayanan and Park, Theorem 1.6](https://arxiv.org/pdf/1910.13433#page=3) implies that a $t$-uniform hypergraph on $M$ vertices admitting a $q$-spread distribution as above is hit, in the sense of containing a whole edge, with probability at least $3/4$ by a uniformly chosen subset of size $\lceil C_0qM\log t\rceil$, for all sufficiently large $t$ and an absolute $C_0$. Assume the displayed size does not exceed $M$. In passing to the theorem's uniform measure on a multiset of edges one may approximate the finitely many probabilities by rational probabilities within a factor two, preserving zero weights. This only doubles the spread parameter, absorbed into $C_0$. The theorem's error tends to zero with $t$.

Fix any sufficiently large $t$ with $\beta_t<\infty$. Let $M$ grow, with this $t$ fixed. With probability tending to one, $Mq_M\le2\beta_t$. Conditional on those graphs, a uniform subset of size $\lceil2C_0\beta_t\log t\rceil$ contains a $t$-clique with probability at least $3/4$. Unconditionally this subset has the original graphon sampling law at its size. Thus the median satisfies the claimed upper bound. For the finitely many smaller $t\ge2$ enlarge the absolute constant using the direct bound $\Pr(K_n<t)\le\exp(t^2\rho_t/n)-1$ in the [threshold formulas](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/clique-thresholds.md), where $K_n$ is the clique number.

## Sharpness

For the constant kernel one, $\beta_t=t=m_t$. To force the logarithmic loss, split the unit interval into $t$ equal parts and put edges exactly between distinct parts. Sample one label independently and uniformly in each part and uniformly permute them. Its $s$-coordinate marginal density is $t^s/(t)_s$ on tuples in different parts and zero elsewhere. Thus $\beta_t=t$ again. A clique of order $t$ now requires every part. At $n=\lfloor t\log t/2\rfloor$ the number of empty parts has expectation $t(1-1/t)^n\sim\sqrt t$ and variance at most its expectation by pairwise nonpositive covariance of the emptiness indicators. The probability of no empty parts tends to zero. This yields $m_t=\Omega(t\log t)$, with the kernel allowed to depend on $t$ as required to test a uniform theorem.
