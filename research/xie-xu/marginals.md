# A necessary reversal of inclusion probabilities

**Reduction for [Xie and Xu, Conjecture 4.4](https://arxiv.org/pdf/2408.09152v2#page=15), 12 December 2026.** This is a conditional result for the stronger product-weight question. The [grouped examples](groups.md) show why a simple bound suggested by the reduction cannot finish the proof.

Let $`\mathcal I`$ be a nonempty downset of subsets of an $`n`$-element ground set. We assume additive 2-augmentation. Whenever $`S,T\in\mathcal I`$ and $`|T|\ge |S|+2`$, some $`x\in T\setminus S`$ has $`S+x\in\mathcal I`$. Give a feasible set weight $`\prod_{i\in S}w_i`$ with all $`w_i\gt0`$. Write $`I_j`$ for total weight at size $`j`$ and $`I_j^+(i), I_j^-(i)`$ for the totals with and without $`i`$. The desired inequality at an internal index $`k`$, with $`\ell=n-k`$, is

```math
 R=\frac{I_{k-1} I_{k+1}}{I_k^2}
 \le \Lambda=\frac{k\ell}{(k+1)(\ell+1)}.
```

We need only consider $`I_{k+1}\gt0`$. All weights one gives exactly clause (iii). A weighted violation alone would not disprove that clause. Replacing integral weights by parallel copies changes the ambient order in the normalization.

## Reduction

Suppose there is any weighted violation. Choose the least ground-set size admitting one, and fix a system and an index giving one at that size. Then there exist positive weights giving a violation at the same index for which some element $`i`$ has

```math
 X_i=\frac{I_{k-1}^+(i) I_{k+1}^-(i)}
              {I_k^+(i) I_k^-(i)}\gt 1.
 \tag{1}
```

The denominators are positive. If that element occurs in no feasible $`(k+1)`$-set, we can require $`X_i\gt 2k/(k+1)`$. More precisely, the limiting marginals in the proof satisfy strict separation inequalities in both directions, and (1) holds for every element with decreasing limiting marginals.

The argument also works in any subclass closed under deletion and contraction of nonloops. Thus proving $`X_i\le 1`$ whenever defined, uniformly in the weights throughout such a subclass, suffices there.

## Proof

The case $`k=1`$ follows by bounding $`I_2`$ by the sum over all pairs of nonloops and using $`\sum w_i^2\ge I_1^2/n`$ on the nonloops. For $`\ell=1`$, the ground set must be feasible, giving the full Boolean lattice and Newton's inequality (or the same pair argument on reciprocal weights). Thus $`k,\ell\ge2`$.

First, $`R\le k`$ for all positive weights. For each ordered feasible pair of sizes $`k-1,k+1`$ transfer one allowed element from the larger to the smaller, with any fixed tie rule. Both resulting sets are feasible, their weight product is unchanged, and a recorded output pair has at most $`k`$ preimages since the moved element belongs to its first member.

Put $`w_i=\exp(v_i)`$ and write $`R(v)`$ for the resulting ratio. For any $`\epsilon\gt0`$ maximize

```math
 \log R(v)-\epsilon\|v\|^2.
```

The bound just proved ensures attainment. Comparing to each fixed $`v`$ shows that at maximizers $`v_\epsilon`$ the unpenalized ratios tend to $`R_*=\sup R\gt\Lambda`$ as $`\epsilon\downarrow0`$. Comparison to zero yields $`\epsilon\|v_\epsilon\|^2\le\log k-\log R(0)`$, so $`\nabla\log R(v_\epsilon)=2\epsilon v_\epsilon\to0`$. This avoids any assumption about attaining the supremum in positive weights.

Along a subsequence take simultaneous limits $`a_i,b_i,c_i`$ of the inclusion probabilities $`I_j^+(i)/I_j`$ at $`j=k-1,k,k+1`$, respectively. The derivative of $`\log I_j`$ with respect to $`v_i`$ is exactly that probability. Hence

```math
 b_i-a_i=c_i-b_i=\delta_i,\qquad
 \sum_i b_i=k,\qquad\sum_i\delta_i=1.
 \tag{2}
```

Deletion preserves augmentation. So does contracting a nonloop, by adjoining it to both sets before applying the axiom. Minimality of $`n`$ gives the weighted inequalities on the $`n-1`$ remaining points at indices $`k-1`$ in the contraction and $`k`$ in the deletion. Dividing by $`I_k^2`$ after restoring the common element weight where applicable, and passing to the limit, gives

```math
 \begin{aligned}
 R_* a_i c_i &\le \Lambda(1-1/k^2)b_i^2,
 \\ R_* (1-a_i)(1-c_i) &\le \Lambda(1-1/\ell^2)(1-b_i)^2 .
 \end{aligned}
```

For a loop the first inequality just reads $`0\le0`$. If $`b_i`$ is zero or one, (2) forces $`a_i=b_i=c_i`$, contradicting one of the two inequalities. Substituting (2) now yields

```math
 |\delta_i|\gt \max\left\{\frac{b_i}{k},\frac{1-b_i}{\ell}\right\}.
 \tag{3}
```

Were all increments positive, summing their first lower bounds would contradict (2). For every negative one,

```math
 \lim X_i=R_*\frac{a_i}{b_i}\frac{1-c_i}{1-b_i}
 \gt\Lambda(1+1/k)(1+1/\ell)=1 .
```

If $`c_i=0`$, then $`a_i=2b_i`$ and (3) gives $`b_i\gt1/(\ell+1)`$, so the limit is $`2R_* /(1-b_i)\gt 2k/(k+1)`$. All conclusions about strict inequalities persist at sufficiently late finite positive weights on the chosen subsequence. This proves the reduction.

**Scope.** The stationarity step may change the weights even when starting from a putative unweighted violation. The reduction supplies necessary conditions and does not resolve [issue 206](https://github.com/1337isnot1337/solved-conjectures/issues/206). This is a written argument without Lean verification or independent review.
