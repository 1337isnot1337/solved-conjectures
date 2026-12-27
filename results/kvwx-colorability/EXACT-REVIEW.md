# Review of the exact independence argument

26 December 2026. An independent OpenAI Codex reviewer checked the two written proofs together. A second reviewer checked the revised construction and its use in the exact argument. The author of the rooted construction also checked the correction argument. No external referee report is claimed. The theorem was later [proved in Lean](FORMALIZATION.md).

The first review used SHA-256 `4766fbb2e56ca96b75ed065170b59d2617f4efcbe3de56577b8927ebd7ee1c9e` for the rooted proof and `6fe308810442daff40936fe82966b42305d3bafc74f2e212c2c0540c7d23f620` for the correction. The later review of the assembled text covered the case $`q\ge n`$ and the explicit reference to Lemma 1. These hashes identify the original review inputs. The linked texts include editorial changes.

## From approximate to exact

The [construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/ROOTED.md) supplies more than a bound on the sum of squares at degree $`\lfloor(\log n)^{3/2}\rfloor`$. The [correction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/EXACT.md) needs individual bounds up to $`\lceil(\log n)^6\rceil`$. We checked the following points.

* In Lemma 1 the cutoff for block sizes depends only on $`\varepsilon`$. The count of labelings, block patterns and tags gives the loss $`\exp(O_\varepsilon(t\log(2+t)+|F|))`$ on a test with $`t`$ endpoints. Keep this loss intact at the larger degree. The replacement by positive rows changes an individual moment by less than $`n^{-2\lceil(\log n)^6\rceil}`$ for large $`n`$. Only the smaller degree is used to sum the squares in the first proof.
* In a row indexed by $`A`$, write $`H=A\triangle B`$. Of its $`u`$ endpoints, let $`s`$ be new. All $`s`$ survive in $`B`$, and at most $`u-s`$ old endpoints can disappear. Consequently the power of $`n`$ in the weighted row sum is $`s-a(2s-u)-bu=-2\gamma s-\gamma u`$. For small fixed $`\kappa`$ the graph count costs at most $`n^{\gamma u/4}`$. The weighted norm bounds the spectral radius, and symmetry then controls the ordinary quadratic form.
* In the $`2p`$-th moment of the nonconstant part, a vertex appearing in just one factor has a surviving incident edge. With $`T`$ endpoint occurrences and $`h`$ vertices in the symmetric difference, there are at most $`(T+h)/2`$ distinct labels. The power after assigning the labels is $`(T+h)/2-aT-bh=-\gamma T-2\gamma h`$. This includes complete cancellation. The two bounds $`|H|\le 2pd`$ and $`|H|\le T\sqrt d`$ serve different purposes. The first permits the use of Lemma 1 and the second controls its exponential loss.
* For $`\delta=n^{-\gamma/8}`$ the tail contributes at most $`n^{-3\gamma p/4-\gamma/8}`$ before multiplying by the dimension bound. Since $`p/d\to\infty`$, even the factor $`2n^{2d+2}`$ leaves this $`o(\delta)`$. The same norm comparison makes the difference functional well defined on restrictions to the support.
* The matrix equation gives $`\mathbb E_P f-\mathbb E_Q f=\mathbb E_P(fg)`$. The extension therefore changes the density to $`1-r`$. Its constant test forces $`\mathbb E_P r=0`$, and $`|r|\le 3\delta`$ keeps every positive atom positive. Applying the identity to the indicator of a specified edge pattern proves exact uniformity.

The target is [Conjecture 19](https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=13) with the [published definition of weak separation](https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=11). The argument excludes even a polynomial strictly above its fair-edge mean on every allowed graph.

## How large can the degree be?

For a fixed $`\tau>0`$, suppose $`n^{1/2+\varepsilon}\le q\le n^{1-\tau}`$. Set $`s=\lceil 2\log_2 q\rceil+1`$ and let $`X`$ count independent sets of size $`s`$. By distributing the vertices as evenly as possible among the color classes, every allowed graph satisfies $`X\ge M=q\binom{\lfloor n/q\rfloor}{s}`$. Indeed, moving a vertex from a class of size $`r`$ to one of size at most $`r-2`$ cannot increase the sum of these binomial coefficients.

Under independent fair edges the mean is $`\binom ns 2^{-\binom s2}`$. Since $`s^2q/n=o(1)`$, expanding the falling factorials gives

```math
\frac{M}{\mathbb E_Q X}
=(1-o(1))2^{(s-1)(s/2-\log_2 q)}
\ge (1-o(1))q .
```

Exact independence through $`\binom s2`$ would force equality of the means of $`X`$. Thus in this polynomial range the squared logarithm has the right order. This comparison leaves the best constant open.

## Earlier moment corrections

[Austrin and Håstad, Theorem 3.1](https://per.austrin.se/papers/indep_stoc.pdf#page=4), give the duality between balanced limited independence on a prescribed support and polynomial separation from the uniform mean. The point here is to establish the required support property for colorable graphs.

[O’Donnell and Zhao, Theorem 1.1](https://arxiv.org/pdf/1806.03569#page=4), bound distance to a uniform-on-small-sets law. Their [correcting mixture](https://arxiv.org/pdf/1806.03569#page=9) may introduce graphs outside the support. Its exponential dependence on the degree also matters at the squared logarithm scale.

[Nagda and Raghavendra, Theorem 5.1 and the compactness remark](https://arxiv.org/pdf/2505.01990#page=18), already obtain exact matching under their assumptions. To check those assumptions on the actual input here, take the space $`V`$ of degree at most $`d`$ and the indicator of one pattern on $`d`$ edges. The ratio of its eighth and fourth norms is $`2^{d/8}`$, forcing their parameter $`c\ge 2^{d/2}`$. By the single-edge computation in the [rooted review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/ROOTED-REVIEW.md), the input signed mean on one edge is $`-q^{-2}`$ up to negligible error. The negative of that sign belongs to the fourfold product space since constants lie in $`V`$. For $`q\le n`$ its [advantage](https://arxiv.org/pdf/2505.01990#page=3) is at least $`q^{-2}-o(n^{-2})`$, exceeding $`1/(8c)`$ eventually for every fixed $`\kappa>0`$. This rules out that direct invocation on the stated input. Other inputs could behave differently.

## Edge independence and the chromatic number

There is a discrepancy with two printed hypotheses in [Alon and Nussboim](https://arxiv.org/pdf/0804.1268#page=6). Take $`p=1/2`$, $`q=\lceil n^{3/4}\rceil`$ and $`k=\lfloor\kappa\log^2 n\rfloor`$. Every graph in the new law has chromatic number at most $`q`$ and independence number at least $`n/q`$.

* In [Observation 2](https://arxiv.org/pdf/0804.1268#page=11), set $`c=1/2`$. Then $`k\ge d(\log n)^{1+c}`$ eventually for every fixed $`d`$. The printed lower bound for the chromatic number has order $`n/\log n`$, exceeding $`q`$.
* In [Observation 3](https://arxiv.org/pdf/0804.1268#page=16), the upper-tail condition $`k\ge S^*+2`$ holds since $`S^*\sim2\log_2 n`$. Its conclusion would bound the independence number by $`S^*+1`$.

The proof of Observation 2 uses Observation 3. A specified set of $`s`$ vertices is independent exactly when all $`\binom{s}{2}`$ associated bits vanish. Independence of just $`s`$ bits does not suffice for $`s\ge4`$. For example, put even parity on the bits of this set and use independent fair bits elsewhere. Every proper subset of those bits is uniform, but the probability that all vanish doubles. For the upper tail, independence through $`\binom{S^*+2}{2}`$ gives the required first moment. This agrees in order with the [overview at constant density](https://arxiv.org/pdf/0804.1268#page=5). We make no claim to priority for identifying the discrepancy or to a correction for varying densities.

## Search limits

The review searched the web and the full-text arXiv index for the authors and both conjecture numbers, weak separation, quiet planting, limited independence and chromatic number, independent-set tails, errata for the two observations, and exact moment correction on prescribed supports. The [companion review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/ROOTED-REVIEW.md) records the comparison with coloring constructions and the limits of the citation search. No earlier proof of this conclusion was located in those searches. Neither that search nor the internal review establishes priority.
