# Positive entropy in an independent base

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3422)

We prove the following extension of [Hochman and Shmerkin, Theorem 1.10](https://arxiv.org/pdf/1302.5792#page=8).

**Theorem.** Let $`a,b>1`$ with $`\ell=\log_b a`$ irrational. Let $`\mu`$ be an ergodic invariant probability of positive entropy for $`T_a x=ax-\lfloor ax\rfloor`$ on $`[0,1)`$. Then for any $`C^1`$ diffeomorphism $`f`$ of the line and $`\mu`$-almost every $`x`$,
```math
 \frac1N\sum_{k=1}^N \delta_{T_b^k f(x)}\longrightarrow P_b
```
weakly, where $`P_b`$ is the Rényi–Parry probability. The exceptional set may depend on $`b,f`$.

Use the [greedy cylinder and entropy facts](https://github.com/1337isnot1337/solved-conjectures/blob/5c43b033cd390a187835854b8c695ae4c81c2113/research/normality-beyond-pisot/GREEDY.md), the [branch lemma](https://github.com/1337isnot1337/solved-conjectures/blob/5c43b033cd390a187835854b8c695ae4c81c2113/research/normality-beyond-pisot/BRANCHES.md) and the [resampling criterion](https://github.com/1337isnot1337/solved-conjectures/blob/5c43b033cd390a187835854b8c695ae4c81c2113/research/normality-beyond-pisot/PROJECTION.md). All entropies below are in bits.

## 1. Conditional laws of the source

Take the stationary two-sided extension of the process of greedy digits, with time zero the first digit of $`x`$. It is ergodic. Let $`\mathcal F_j`$ be the digits strictly before time $`j`$. Write $`Y_j=T_a^jx`$ for $`j\ge0`$ and $`\lambda_j`$ for the law of $`Y_j`$ given $`\mathcal F_j`$. The future digits determine the remainder. Use translates of a single version of the conditional law. Then $`(\lambda_j,Y_j)`$ is a stationary ergodic process with one-time law
```math
 \rho(d\lambda,dy)=\mathcal D(d\lambda)\lambda(dy).
```

In this section $`h>0`$ denotes the entropy in bits per digit. This is the dynamical entropy since the partition generates. In particular $`\mu`$ is atomless, since an ergodic measure with an atom is supported on a finite orbit. Let $`W_m`$ be the first $`m`$ digits and $`C_m(y)`$ the corresponding half-open cylinder. For $`\rho`$-almost every pair,
```math
 -\frac1m\log_2\lambda(C_m(y))\longrightarrow h.
 \tag{1}
```
Indeed, by the conditional probability chain rule the negative logarithm under the law of the past is the sum of the one-digit informations given the entire past at each step. Their common expectation is the entropy rate, by the finite-alphabet chain rule and convergence of conditional probabilities. Apply the ergodic theorem. In particular $`\mathcal D`$-almost all $`\lambda`$ are atomless.

Fix $`0\lt\sigma\lt h/(2\log_2 a)`$. For arbitrarily high joint probability we can require
```math
 \lambda(C_m(y))\le 2^{-hm/2}\quad(m\ge m_0)
```
with a common $`m_0`$. Call the sections of this event $`B_\lambda`$. For an interval of length between $`a^{-m-1}`$ and $`a^{-m}`$ at most $`3(m+1)`$ depth-$`m`$ cylinders meet it. For cylinders meeting $`B_\lambda`$ use the bound above. Absorbing the finitely many other scales gives
```math
 \lambda(B_\lambda\cap J)\le C|J|^\sigma .
 \tag{2}
```

We will need the following information estimate for a pair $`(\lambda,Y)`$ of law $`\rho`$.
```math
 I_\rho(\lambda;[Y]_n)=o(n),\qquad [y]_n=\lfloor 2^n y\rfloor .
 \tag{3}
```
For $`m=\lceil n/\log_2 a\rceil`$ the prefix determines the cell up to bounded ambiguity. The entropy of $`W_m`$ is $`mh+o(m)`$ and its conditional entropy given $`\lambda`$ is exactly $`mh`$, because its distribution conditional on the past depends only on $`\lambda`$. This proves (3).

The estimate remains true with $`\rho`$ replaced by any fixed probability $`\rho'\le C_0\rho`$. To see this, write $`R`$ for the law of $`(\lambda,[Y]_n)`$ under $`\rho`$ and $`Q`$ for the product of its marginals. For $`L=\log_2(dR/dQ)`$, the mean of $`L_-`$ under $`R`$ is at most $`1/(e\log 2)`$ by the maximum of $`-u\log_2 u`$ on $`[0,1]`$, with natural logarithm in the denominator. Therefore $`\mathbb E_R L_+=o(n)`$. The corresponding law $`R'`$ under $`\rho'`$ satisfies
```math
 I_{\rho'}(\lambda;[Y]_n)
 \le D(R'\Vert Q)\le \log_2 C_0+C_0\mathbb E_R L_+=o(n).
```

## 2. Limits of the observed process

In the branch lemma use $`c=1`$, zero translation, and the past just described. Its condition (1) follows from ergodicity. In detail, each $`m_q(k)=\lceil(k+q)/\ell\rceil`$ has multiplicity at most $`\lceil\ell\rceil+1`$ as $`k`$ increases. Among the first $`N`$ observations the indices are at most $`(N+q)/\ell+1`$. Thus for each fixed $`q`$ the upper frequency of $`p_L(\lambda_{m_q(k)})\ge\epsilon`$ is bounded by
```math
 \frac{\lceil\ell\rceil+1}{\ell}
 \mathcal D\{\lambda:p_L(\lambda)\ge\epsilon\}.
```
Use the ergodic theorem on the full sequence of indices, then disintegrate given $`x`$ and use boundedness to pass the upper bound to the conditional averages. This works simultaneously for all integer $`q,L`$ and positive rational $`\epsilon`$. The bound is independent of $`q`$ and tends to zero with $`L`$, by atomlessness.

Fix a typical $`x`$. Put $`j=\lfloor k/\ell\rfloor`$, $`t_k=k-j\ell`$. Take any limit $`P`$ of the laws of $`(t_k,\lambda_j,T_b^k f(x),Y_j)`$ averaged over time and over pasts conditional on $`x`$. The $`X`$ marginal is a subsequential empirical limit on the original orbit. The marginal of $`t`$ is uniform on $`[0,\ell]`$ by irrational rotation. The same multiplicity argument with a countable dense family of nonnegative continuous tests gives
```math
 P_{\lambda,Y}\le \frac{\lceil\ell\rceil+1}{\ell}\rho .
 \tag{4}
```
Consequently (2) holds on sets of arbitrarily high $`P`$-probability, (3) holds under $`P`$, and $`\lambda`$ is almost surely atomless under $`P`$.

The branch lemma gives the conditional absolute continuity required for resampling with slope $`f'(x)b^t`$. In particular $`X`$ and $`Y`$ are atomless. The marginal on $`(t,X,Y)`$ is invariant under
```math
 (t,X,Y)\mapsto
 (t+1-\ell r(t),\ T_b X,\ T_a^{r(t)}Y),\qquad
 r(t)=\lfloor(t+1)/\ell\rfloor.
 \tag{5}
```
Indeed these are exactly the updates before passing to the limit, and the finitely many discontinuities in each coordinate have zero marginal mass. We do not require stationarity including the conditional measure coordinate.

## 3. Information in the rotation

Under this stationary law let $`R_i`$ denote the integer $`r(t_i)`$ at time $`i`$. Let $`D_i`$ record the next digit of $`X_i`$ in base $`b`$ and the next $`R_i`$ digits of $`Y_i`$ in base $`a`$, allowing the empty word. These observations have a finite alphabet. For $`i\ge0`$ the schedule has partial sums
```math
 \sum_{i=0}^{m-1}R_i=\lfloor(t+m)/\ell\rfloor .
```
The thresholds in the initial phase $`t`$ are dense in $`[0,\ell]`$ by irrationality. Hence the infinite future schedule determines $`t`$ almost surely. The length-$`m`$ schedule has at most $`m+1`$ possibilities since each partial sum contributes at most one interior threshold.

Use the notation $`D_i^j=(D_i,\ldots,D_j)`$, and similarly for $`R`$. In a stationary two-sided extension,
```math
 \begin{aligned}
 I(t;D_0^{m-1})
 &\le \log_2(m+1)+H(D_0^{m-1}\mid R_0^{m-1})
      -H(D_0^{m-1}\mid R_{\mathbb Z})\\
 &=o(m).
 \end{aligned}
```
Indeed both conditional entropies divided by $`m`$ tend to
$`H(D_0\mid D_{-\infty}^{-1},R_{\mathbb Z})`$. This is a lower bound by the chain rule and stationarity. For an upper bound on the first entropy rate, except for $`2d`$ end terms, condition only on the preceding $`d`$ digits of the observation process and the schedule window from $`-d`$ through $`d`$ relative to each time. First let $`m`$ and then $`d`$ tend to infinity. The second conditional entropy is at most the first.

The observation word concatenates into $`m`$ base-$`b`$ digits and $`m/\ell+O(1)`$ base-$`a`$ digits. Taking $`m=\lceil n/\log_2 b\rceil+O(1)`$ with a sufficiently large fixed additive constant gives
```math
 I(t;[X]_n,[Y]_n)=o(n),
```
since both cells are known up to bounded ambiguity.

## 4. Conclusion

Use the case of constant $`E`$ in the resampling criterion. All its hypotheses hold, by (2)–(4), the branch lemma and the last information estimate. Hence $`H([X]_n)=n+o(n)`$. Invariance in (5) and the greedy entropy argument give $`P_X=P_b`$. Every empirical subsequence has a further subsequence with a joint limit by compactness. Since each gives the same marginal, the original empirical measures converge as asserted.

The conclusion also holds if almost every ergodic component of the invariant source has positive entropy, by integrating the almost sure statements. In particular a probability invariant for both maps with this source hypothesis must be $`P_b`$, by averaging the base-$`b`$ orbit and using invariance. Since it is absolutely continuous it is then also $`P_a`$.
