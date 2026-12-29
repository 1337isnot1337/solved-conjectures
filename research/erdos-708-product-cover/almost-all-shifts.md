# The Erdős–Surányi coefficient for almost every shift

**Source update, 29 December 2026.** [Ali Romman’s `pointwise_resolution`](https://github.com/aliromman/math/blob/96b1fe6931e208eac114c9d70b424017af5d360d/conjectures/ErdosSuranyi708/Proof.lean#L24-L30) gives $`g(n)\le 2n`$ for **every** positive $`n`$. The [statement](https://github.com/aliromman/math/blob/96b1fe6931e208eac114c9d70b424017af5d360d/conjectures/ErdosSuranyi708/Statement.lean#L34-L42) allows an arbitrary integer shift and at most twice as many distinct selections as inputs. GitHub records public push `28662286847` at 22:00:34 UTC on 28 November 2026. I matched the event to the source revision cited in [Tripodo’s chronology](https://github.com/jjtripodo-lgtm/erdos-708-unrestricted/blob/9d880a33c07913f30051921ede85b029f5a9fc2c/README.md#L9-L16). [Romman’s earlier argument](https://github.com/aliromman/math/blob/fc23703ea936a323d2eb4de7ce252d0fa45b40df/conjectures/ErdosSuranyi708/Proof.lean#L9-L19) already gives the asymptotic upper bound. A [subsequent revision passed CI](https://github.com/aliromman/math/actions/runs/46211230895/job/141185176662) on 29 November, when [PR 120](https://github.com/aliromman/math/pull/120) also merged.

[John Tripodo](https://hexagonmath.org/pdf/2612.01369v1#page=1) and [Rian-T](https://github.com/Rian-T/erdos-708/blob/d14b226db70f2bdb6c8d6d23ed21eea59cb3c69f/formal/Erdos708.lean#L92-L107) also give the all-size bound. [Denis Paliy](https://github.com/DenisUkranian/erdos-708-research/blob/c97488e0e6d42e100f665b920b86d00b5524ae50/README.md) reports $`g(n)\le 2n-1`$ and a deficit of order $`\sqrt n`$. [Maxwell Flanagan](https://github.com/mfflanag1/erdos-708/blob/b89ca0eb87e87c4386e7d0cec8fff8c5a0e04f53/eventual/README.md) reports an [eventual formula](https://github.com/mfflanag1/erdos-708/blob/b89ca0eb87e87c4386e7d0cec8fff8c5a0e04f53/eventual/proof/EventualCheck.lean#L16-L23) $`g(n)=2n+1-w`$ with $`w`$ least such that $`w(w+1)\ge6n`$. The formula has no explicit starting point. Flanagan credits OpenAI Codex for the argument and Claude for the Lean formalization, which builds on Paliy’s and Tripodo’s work. I compared the public statements and records without rebuilding Lean or refereeing the arguments.

**Archived partial result, December 12, 2026.** The November 28 argument below allows exceptional shifts. On November 29 [begcdn](https://github.com/begcdn/erdos-708/tree/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f) supplied the uniform asymptotic bound for **all** shifts. See the [quantified theorem](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/PrizeStatement.lean), [written account](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/Proof.pdf) and [external check receipt](https://isitsolved.com/lean/receipts/a120fef1655b). This settles the asymptotic target of [issue #233](https://github.com/1337isnot1337/solved-conjectures/issues/233) under the at-most convention. The stronger all-size bound $`g(n)\le2n`$ in [Erdős, pp. 34–35](https://hrj.episciences.org/125/pdf#page=2) is a separate statement, addressed above. No new solution or independent kernel check is claimed here.

For $n$ distinct integers $A\subseteq[2,M]$ with largest element $M$, write $g(A,x)$ for the least number of elements of $[x+1,x+M]$ whose product is divisible by $\prod_{a\in A}a$. There exist absolute sequences $\epsilon_n,\eta_n\to0$ such that, for **every** such $A$, the shifts $x\ge0$ satisfying

```math
g(A,x)\le(2+\epsilon_n)n
```

have natural density at least $1-\eta_n$. The exceptional shifts may depend on $A$. The numbered [Erdős problem #708](https://www.erdosproblems.com/708) requires the same size bound at every shift.

We use the [one-prime-power completion](prime-power-completion.md), the [variance lemma for divisibility functions](radial-interval-variance.md), and Wang's published large-prime extension argument. For $M\ge16n^2$ Wang already obtains $2n$ at every shift, so assume $n\lt M\lt16n^2$. Set $L=\log M$ and $H=\log(M/n)$. [Wang's manuscript and source](https://github.com/science-prince/erdos-708-interval-divisor-covers)

## Fractional selections and their prime-power counts

Retain the set $A_0$ of inputs supported on primes at most $8n$, with $m=|A_0|$. Work modulo $D$, the least common multiple of the integers from $1$ through $M$. At a uniform residue, the valuations capped at $\lfloor\log_p M\rfloor$ have the law of the independent geometric valuations in the completion lemma, capped at the same heights. This is the Chinese remainder theorem.

Apply the completion and marking construction with $A_0$. For a residue $b$ let $x_b$ be the conditional probability of a mark given its capped valuation vector. For each $p\le8n$ and $j\ge1$ with $p^j\le M$, let $h_{p,j}(b)$ be the conditional probability of a mark and $p^j\mid J$. These functions depend only on the greatest common divisor with $D$. We have $h_{p,j}(b)\le x_b1_{p^j\mid b}$ since $J$ divides the independent geometric integer in the coupling. A marked completion $a=JQ$ occurs with mass $(1-\delta_a)/M$. Write $s_p$ for $M$ times the probability of a mark for which $Q$ is a positive power of $p$. Then $\sum_p s_p\le m$.

Use $\mathbb E$ for expectation at a uniform residue, and select $x_b$ fractionally at each of the $M$ sites of a random shift $I$. The mean cost is $M\mathbb E x_b\le m$. Let

```math
e_p=\sum_{j:p^j\le M}\max\left(0,M\mathbb E h_{p,j}-\sum_{b\in I}h_{p,j}(b)\right).
```

The expected positive excess of cost over $m$ is $O(\sqrt{n\log\log(3M)})$. Also $\mathbb E\sum_p e_p=o(n)$ uniformly in $A$, as follows. Let $D_{p,j}$ count the inputs in $A_0$ divisible by $p^j$. The variance lemma and Cauchy–Schwarz bound each expected positive deviation by $O(\sqrt{D_{p,j}\log\log(3M)})$, since $M\mathbb E h_{p,j}\le D_{p,j}$. For primes up to $n^{1/4}$ there are $O(n^{1/4}L)$ levels and their $D_{p,j}$ sum to $O(nL)$. For larger primes through $8n$, there are $O(n/\log n)$ levels since each prime has a bounded number of powers through $M$. The sum of their $D_{p,j}$ is $O(n)$ by the logarithm of each input. Applying Cauchy–Schwarz separately proves the estimate. Markov's inequality now gives a set of shifts of density $1-o(1)$ where both the cost excess and $\sum e_p$ are $o(n)$, with uniform error sequences. Fix such a shift.

## Bounding the cost of the unmarked mass

The completion lemma gives $\delta_a\ll(1+W(a))/L$. Write $\Omega(a)$ for the total number of prime factors with multiplicity. In the range $H\le L^{1/3}$, handle every prime-power atom of the residual mass $\delta_a$ individually, treating $p^{v_p(a)}$ as one atom. Their combined fractional cost is bounded by

```math
\sum_{a\in A_0}\delta_a\omega(a)\ll \frac1L\sum_{a\in A}(1+\Omega(a))^2=o(n).
```

Indeed the mean of $(3/2)^{\Omega(b)}$ on $[1,M]$ is at most a fixed power of $\log(3M)$. To see this, expand by divisors with the nonnegative multiplicative coefficients whose value at $p^j$ is $(3/2)^j-(3/2)^{j-1}$. Counting multiples by $M/d$ gives the claimed bound by an Euler product, as $3/2\lt2$. Markov's inequality gives on $A$ a tail bound $\min(1,C\exp(H+C\log\log(3M)-t\log(3/2)))$ for $\Omega\ge t$. Summing the tail gives a mean square of $O((1+H+\log\log(3M))^2)=o(L)$.

In the range $H>L^{1/3}$ put $T=M/(8n)$. Separate each atom greater than $T$. Group the remaining atoms of each input in successive bins of product at most $T$, starting a new bin whenever the next atom would exceed $T$. Products of consecutive complete pairs of bins exceed $T$. Therefore the number of separated atoms plus bins per input is $O(1+L/\log T)=O(L/H)$. Their total fractional cost is

```math
O\left(\frac1H\sum_{a\in A}(1+W(a))\right)=o(n).
```

For every fixed $t>0$, the mean of $\exp(tW(b))$ on $[1,M]$ is $O_t((\log(3M))^{C_t})$. Indeed $W(p^j)=1+1/2+\cdots+1/j$, so the values at $p^j$ grow at most polynomially in $j$ after exponentiation. The same nonnegative divisor expansion bounds the mean by an Euler product. Each local factor is $1+O_t(1/p)$, including the convergent factor at $2$. Jensen's inequality on $A$ gives a mean for $W$ at most $(H+C_t\log\log(3M)+O_t(1))/t$. Divide by $H$, take a limit superior, and then let $t$ tend to infinity. This proves the uniform little-oh claim.

## Repairing the prime coordinates

For each $p$ let $t_p$ be the sum of $\delta_a$ over residual atoms for $p$ handled individually. In the sparse range this counts only the separated atoms. Reserve the residual contributions of the binned atoms for later. At level $p^j$, after omitting the reserved contributions, the deficit of the initial fractional selection is at most $s_p+e_p+t_p$. In fact the marked $J$ accounts in expectation for all marked source mass at that level except possibly marks with $Q$ a power of $p$. The observed sum of $h_{p,j}$ loses at most $e_p$. The remaining unmarked demand at this level outside the bins is at most $t_p$.

For each $p$, add at most $s_p+e_p+t_p$ of unused site capacity in decreasing order of $v_p(b)$. At each level this adds at least the smaller of that budget and the total remaining capacity at the level, unless the level was already filled by previous additions, which only helps. The total capacity on the level is at least $D_{p,j}$ by counting multiples in the interval. Thus all levels for $p$ are covered up to their reserved contributions. This step costs at most $m+o(n)$ in all.

For a remaining bin of product $d\le T$ from source $a$, put an additional $\delta_a$ of fractional mass on multiples of $d$. Each such bin has at least $8n$ candidate sites. The total mass at all stages, including all these bins, is at most $2m+o(n)\lt3n$ for large $n$, so their unused capacities suffice. This increment supplies each valuation of $d$ with the required multiplier. We now have a boxed fractional cover of the full prime valuations of $A_0$. A minimum-cost vertex for these constraints has at most $\pi(8n)$ nonintegral site variables: otherwise their columns are linearly dependent and a small perturbation in both directions preserves feasibility. Rounding them up gives a set $B_0$ of cost at most $2m+o(n)$.

## Restoring the other inputs

For each excluded $a$ choose a prime $p_a>8n$ dividing it. For each fixed chosen prime, select as many distinct target multiples as there are inputs that chose it; the original interval $[1,M]$ contains that many. Their union has at most $n-m$ sites, and an overlap with $B_0$ is harmless since the retained sources use none of those primes. Now put each nonunit cofactor $a/p_a$ on a fresh multiple. It has at least $p_a>8n$ candidates while the eventual total number of sites is at most $2n+o(n)$. Every cofactor uses a different site outside the earlier selections. This proves the asserted bound. Good residues modulo $D$ have their periodic density among nonnegative shifts. The success event itself is periodic for fixed $A$, since capping valuations at the full product demands suffices to decide it.
