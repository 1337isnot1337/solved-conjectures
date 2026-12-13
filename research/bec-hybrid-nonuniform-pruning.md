# Hybrid nonuniform pruning for booked BEC cliques

**Status:** Structural partial at Bollobás–Eldridge–Catlin equality. Direct written self-audit only. No independent review, Lean certification, unrestricted resolution, or priority claim.

Keep the common booked-clique, smooth-core and downstream marked/reserve hypotheses of the [mixed-interface theorem](https://github.com/1337isnot1337/solved-conjectures/blob/312131bb5a6acd2add065745550c069ba1855465/research/bec-mixed-sparse-dense-booked-interfaces.md), including the tighter light condition and at least $`s/3`$ unmarked slots per booked clique. Replace its interface-specific tests and new filler charges by the conditions below.

For each nonempty interface e between unmarked slots of distinct booked cliques choose a threshold $`0<\delta_e\le1`$. At each booked clique A require $`\sum_{e\ni A}1/\delta_e\le s/256`$. Write $`M_e`$ for the edge count and $`d_e(y)`$ for the degree of a slot y in e. Given weights b on the interfaces incident to A and a subset C of these interfaces, define

~~~math
Q_A(b,C)=\sum_{e\notin C}\delta_e b_e+
(1+1/s)\left(\frac{6}{s}\sum_{e\in C}b_e+
10\log s\max_{e\in C}\delta_e b_e\right).
~~~

All sums here are over interfaces incident to A; empty maxima are zero. Choose a subset $`C_A`$ for the filler-row charge and, separately, a subset $`C_y`$ for each unmarked slot y of A. Require

~~~math
|A|+H_A+\left\lceil2048Q_A(M,C_A)\right\rceil\le s+1,\qquad
Q_A(d(y),C_y)\le1/1024.
~~~

Here the foreign-mark charge $`H_A`$ is unchanged. Then the graphs pack against every red graph of maximum degree at most s. The subsets are part of the numerical test and can differ at the two ends of an interface, between slots, and between row and slot tests.

## One layout with nonuniform thresholds

Use the s prospective independent red pools of size $`s+1`$ and pad the booked-clique positions to s. A red pool pair is heavy at an interface e if its red edge count is at least $`\delta_e s^2`$. The [weighted layout proof](https://github.com/1337isnot1337/solved-conjectures/blob/7674db8d36ed72f658a3dc52c66f8b482bcc72e2/research/bec-weighted-dense-booked-interfaces.md) bounds the canonical event-probability sum at any layout row or column by $`2W/(s-1)`$, with $`W=\max_A\sum_{e\ni A}1/\delta_e\le s/256`$. Thus the event G of avoiding all heavy placements has positive probability. The probability under G of any canonical specification of $`\ell`$ assignments is at most $`\exp(\ell/8)`$ times its original probability. This uses the same [conditional canonical estimate](https://github.com/1337isnot1337/solved-conjectures/blob/71db76b14ba3254b21543679a7315a11f7770575/research/bec-unmarked-booked-interfaces.md#preserve-the-light-row-bound-after-conditioning).

Fix a candidate source pool I, a booked position A, and one of the indicated weight/subset choices. Set $`a_J=e_R(I,J)/(s(s+1))`$ for other pools and zero for I. Write $`a_{JD}=a_J`$ if D is the other position on an interface in C and the pair I,J is not heavy there; otherwise put $`a_{JD}=0`$. Let $`b_D=b_e`$ for these positions and zero elsewhere, and $`Y=\sum_J a_{J,\pi(J)}b_{\pi(J)}`$ for the random assignment $`\pi`$. Put $`B=\max_{e\in C}\delta_e b_e`$ and $`\bar b=s^{-1}\sum_{e\in C}b_e`$. The case $`B=0`$ contributes no load. Otherwise take $`\theta=1/B`$.

For $`\ell`$ distinct J indices, the unconditional expectation of the product of their assigned terms is at most

~~~math
\frac{1}{(s)_\ell}\prod_J\left(a_J\sum_D b_D\right)
\le e^\ell(\bar b)^\ell\prod_J a_J .
~~~

The first inequality drops the distinctness restriction in the numerator and uses $`0\le a_{JD}\le a_J`$. The second uses $`s^\ell/(s)_\ell\le e^\ell`$: the sum of $`-\log(1-j/s)`$ over $`0\le j<\ell`$ is bounded by its integral over $`[0,\ell]`$, and the integral is at most $`\ell`$, including at $`\ell=s`$. Conditioning on G adds a factor at most $`\exp(\ell/8)`$ to this nonnegative product expectation. Expand the exponential moment as a product just as in the [layout-sensitive argument](https://github.com/1337isnot1337/solved-conjectures/blob/4a936148e00646416a2d0963c81a3615fff46931/research/bec-layout-sensitive-interface-pruning.md): the chord bound applies since $`\theta a_{JD}b_D\le1`$, and $`\sum_Ja_J\le1`$. It gives

~~~math
\mathbb E[\exp(\theta Y)\mid G]\le
\exp(e^{9/8}(e-1)\theta\bar b).
~~~

Since $`e^{9/8}(e-1)<6`$, the probability under G of $`Y>6\bar b+10B\log s`$ is at most $`s^{-10}`$. There are at most $`s^2+s^2(s+1)`$ tests over candidates I and clique or slot choices. Fix one layout in G passing all. When I is assigned to A, none of the positive-weight terms at the actual destinations are dropped as heavy. The interfaces outside C are controlled deterministically by G and their individual thresholds. Consequently for every tested weight choice the full-pool weighted sum, divided by $`s^2`$, is at most $`Q_A(b,C)`$. The factor $`1+1/s`$ converts the normalization only for the concentrated terms; deterministic terms use the original heavy threshold $`\delta_e s^2`$.

## Fill the booked cliques

For each red row x in the prospective pool at A its normalized conflict load is $`s^{-2}\sum_{e=AD} M_e d_R(x,P_D)`$. The sum over x is at most $`Q_A(M,C_A)`$. Prune above $`1/2048`$ just as in the [aggregate row argument](https://github.com/1337isnot1337/solved-conjectures/blob/71503ca8ec7ae3d74111612ce31c77ba6872d54a/research/bec-aggregate-dense-row-pruning.md). Capacity permits exact fillers after both pruning and the marked exclusions. Using at least $`s/3`$ fillers at each end, the canonical endpoint sum is at most $`9/2048`$ at a red row and $`9Q_A(d(y),C_y)\le9/1024`$ at a blue slot. Both are below $`1/64`$; the earlier filler lemma packs the interfaces and preserves the light-row bounds. The marked, core and reserve steps are unchanged.

## An exact-threshold family needing both accounts

Take the [layout-sensitive exact-equality example](https://github.com/1337isnot1337/solved-conjectures/blob/4a936148e00646416a2d0963c81a3615fff46931/research/bec-layout-sensitive-interface-pruning.md#strict-gain-at-exact-bec-equality), with center and $`q=\lfloor s^{2/5}\rfloor`$ leaves of order $`c=s-\lfloor s/64\rfloor+1`$, and k-regular interfaces for $`k=\lfloor s^{1/4}\rfloor`$. Carve one more clique of order c out of the buffer, with no marks or core attachments. Add a complete bipartite interface from the center to this new leaf, on $`t'=\lfloor s/2^{24}\rfloor`$ slots at each end. The new maximum external degree is at most $`kq+t'`$, smaller than $`\lfloor s/64\rfloor`$ for large s; the old marked slots still attain degree s. All additions consume only a vanishing fraction of the buffer.

Use $`\delta_e=1/(10^7 k\log s)`$ on the regular interfaces and $`512/s`$ on the quadratic interface. At the center the reciprocal sum is $`s/512+o(s)`$, and elsewhere no larger. For every test put regular interfaces in C and the quadratic interface outside C. At the center the concentrated slot term is at most $`(1+1/s)(6kq/s+10/10^7)`$ and the quadratic term is at most $`512t'/s\le1/32768`$. Their sum is below $`1/1024`$ for large s. The extra deterministic row charge before the factor 2048 is at most $`512(t')^2/s\le s/2^{39}`$. The concentrated row charge before that factor is at most $`(1+1/s)(6qkc/s+10c/10^7)`$. Together they fit the retained slack $`\lfloor s/64\rfloor`$ after multiplying by 2048 and rounding. Leaves cost no more.

The previous single-regime layout-sensitive theorem would need an interface cap at least $`t'`$, making its quotient cap less than one for large s. The previous weighted aggregate theorem cannot declare the regular interfaces sparse, since each already has more than order s edges. Assigning all q of them dense forces the same superlinear center charge as before by Cauchy–Schwarz. This comparison is for the given decomposition, not a nonpacking example.

## Audit and scope

Checked the bound for distinct assignments with row-dependent clipping, the common conditioning and simultaneous tests, the two different normalizations, and degree, capacity and separation for the family at equality. The supplied smooth core and booked decomposition remain genuine hypotheses. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) give fixed-slack and fixed-degree results; an exact large-order manuscript for Kun's announcement was not verified. No priority claim is made.
