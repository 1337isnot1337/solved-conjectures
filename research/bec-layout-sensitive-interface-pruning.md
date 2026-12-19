# Layout-sensitive pruning for growing booked-clique interfaces

**Status:** Structural partial at Bollobás–Eldridge–Catlin equality. Direct written self-audit only. No independent review, Lean certification, unrestricted resolution, or priority claim.

Keep the booked-clique hypotheses and downstream marked/core/reserve hypotheses of the [mixed-interface theorem](https://github.com/1337isnot1337/solved-conjectures/blob/312131bb5a6acd2add065745550c069ba1855465/research/bec-mixed-sparse-dense-booked-interfaces.md), including the tighter light bound and at least $s/3$ unmarked slots per booked clique. Replace all sparse/dense interface conditions and pruning charges by the single following model of unmarked inter-clique edges.

Let $k=k(s)\ge1$ bound each unmarked slot's degree into any one other booked clique, and take $\delta=1/(10^7 k\log s)$. Require each unmarked slot's total degree into all other booked cliques to be at most $s/16384$, and the unmarked quotient degree to be at most $\delta s/1024$. For A let $M_{AD}$ be the number of unmarked edges to D, $S_A=\sum_D M_{AD}$ and $B_A=\max_D M_{AD}$, with maximum zero if there is no interface. The capacity condition is $|A|+H_A+F_A\le s+1$ with

~~~math
F_A=\left\lceil2048(1+1/s)\left(2S_A/s+10\delta B_A\log s\right)\right\rceil .
~~~

Here $H_A$ is the unchanged foreign-mark charge. The graphs then pack against every red graph of maximum degree at most s. No separate edge-count cap is imposed on an interface. The bound k need not be constant.

## Two simultaneous tests on the whole-pool layout

Use the same s independent prospective red pools of size $s+1$ and pad the booked quotient to s positions. Call a distinct pool pair heavy if its red edge count is at least $\delta s^2$. The heavy graph has maximum degree at most $2/\delta$, from the red degree bound. Forbid a quotient edge from receiving a heavy pair by the canonical events fixing two assignments. At any row or column the event probability sum is at most $2\Delta/(\delta(s-1))$ with quotient maximum degree $\Delta\le\delta s/1024$. Thus the avoidance event G has positive probability and the probability of a canonical specification of $\ell$ assignments under G grows by a factor of at most $\exp(\ell/8)$, as in the [conditional layout estimate](https://github.com/1337isnot1337/solved-conjectures/blob/71db76b14ba3254b21543679a7315a11f7770575/research/bec-unmarked-booked-interfaces.md#preserve-the-light-row-bound-after-conditioning).

For each candidate source pool I, set $a_J=e_R(I,J)/(s(s+1))$ for nonheavy distinct pairs and zero otherwise. Then $\sum_J a_J\le1$ and $a_J\le\delta$. For nonnegative weights $b_D$ on the padded positions bounded by B with mean $\bar b$, write $Y=\sum_J a_J b_{\pi(J)}$ for the layout $\pi$. When B is positive, let $\theta=1/(\delta B)$. The [canonical product-moment calculation](https://github.com/1337isnot1337/solved-conjectures/blob/9d186ea56737748c56affdd5c81887c275673f6a/research/bec-growing-unmarked-booked-degree.md#obtain-a-light-layout-simultaneously) yields

~~~math
\mathbb E[\exp(\theta Y)\mid G]\le\exp(e^{1/8}(e-1)\theta\bar b).
~~~

For completeness, expand the product with factors $1+(\exp(\theta a_Jb_{\pi(J)})-1)$ and bound each parenthesis by $(e-1)\theta a_J b_{\pi(J)}$, since the exponent is at most one. On a term with $\ell$ distinct indices, conditioning on G increases the expected product of their nonnegative assigned weights by at most $\exp(\ell/8)$. Without conditioning, the product's expectation is at most $\bar b^\ell$ by the elementary symmetric mean inequality. Summing the expanded terms and using $\sum_J a_J\le1$ proves the estimate. Zero weights require no test.

- **Slot test:** For each unmarked slot y and candidate I, put $b_D=d_B(y,D)$ on other booked cliques, zero elsewhere. Here $B=k$ and $\bar b\le1/16384$. With $\theta=10^7\log s$, the probability of $Y>1/2048$ under G is below $s^{-30}$.
- **Clique test:** For each booked clique A and candidate I, put $b_D=M_{AD}$, so $B=B_A$ and $\bar b=S_A/s$. Because $e^{1/8}(e-1)<2$, the probability of $Y>2S_A/s+10\delta B_A\log s$ under G is at most $s^{-10}$.

There are at most $s^2(s+1)$ slot tests and at most $s^2$ clique tests, so all hold in some layout in G. The tests were done for every candidate I without conditioning on which pool lands in A. Once I is the actual pool at A, no positive-weight term in those tests was dropped as heavy, by G.

## Pruning and filling

The clique test bounds the sum over x in the full prospective pool $P_A$ of each row's normalized load:

~~~math
\sum_{x\in P_A}s^{-2}\sum_D M_{AD}d_R(x,P_D)
 \le (1+1/s)(2S_A/s+10\delta B_A\log s).
~~~

Prune x if its individual normalized load exceeds $1/2048$. By the displayed bound, their number is at most $F_A$. This is the [aggregate pruning argument](https://github.com/1337isnot1337/solved-conjectures/blob/71503ca8ec7ae3d74111612ce31c77ba6872d54a/research/bec-aggregate-dense-row-pruning.md), but now the budget uses a simultaneous bound on the actual layout rather than summing the maximum allowed pairwise densities. After also excluding marked conflicts, capacity leaves enough fillers. Choosing exact filler subsets cannot increase any measured degree or pooled edge count.

In the product of the filler permutations, a two-assignment conflict event has probability at most $9/s^2$. Therefore the sum at a red row is at most $9/2048$ by pruning. At a blue slot the sum is at most $9(1+1/s)/2048$ by the slot test, counting at most $d_B(y,D)e_R(P_A,P_D)$ events before subsetting. Both lie below $1/64$. The existing conditional filler lemma thus ensures a packing of unmarked interfaces while preserving the light rows. The marked, core and reserve steps are unchanged.

## Strict gain at exact BEC equality

Use the [growing-sparse-star family](https://github.com/1337isnot1337/solved-conjectures/blob/9d186ea56737748c56affdd5c81887c275673f6a/research/bec-growing-unmarked-booked-degree.md#equality-with-growing-unmarked-degree), retaining its marked slots, smooth core and buffer of order $s^2$ but deleting its original edges between booked cliques. Carve one center and $q=\lfloor s^{2/5}\rfloor$ leaf cliques from the buffer, each of order $c=s-t+1$ with $t=\lfloor s/64\rfloor$. Delete their old buffer edges. They have no marks or core attachments. Connect the center to each leaf by a k-regular bipartite graph, with $k=\lfloor s^{1/4}\rfloor$; for example use k distinct cyclic shifts on equally sized indexed cliques. The center's unmarked external degree is $kq=o(s)$, and its quotient degree q is eventually at most $\delta s/1024$. In particular, every new vertex has total blue degree at most s. The old marked slots still attain s. The $O(s^{7/5})$ extra booked slots consume a vanishing proportion of the old buffer, preserving its strict load/width margins as well as the cap on the number of cliques. This is still exact equality at red maximum degree s.

At the center $S_A=qkc$ and $B_A=kc$. The new charge divided by s tends to $2048\cdot10/10^7<1/64$. Leaves cost no more. Thus the new charge fits inside t spare positions with no foreign marks. Each interface has $kc=\omega(s)$ edges, ruling out the old sparse designation. For any eligible dense thresholds $\delta_e$ of the prior weighted theorem, Cauchy–Schwarz and the center's reciprocal budget give

~~~math
\sum_{e\ni A}\delta_e M_e=kc\sum_{e\ni A}\delta_e
 \ge 256kcq^2/s .
~~~

This is $\Omega(kq^2)=\omega(s)$. Even the previous improved aggregate theorem fails its capacity test on this prescribed family. This separates sufficient conditions rather than proving the graphs nonpackable by some other method.

## Audit and source boundaries

Checked the common conditioning for both tests, the candidate-source quantification, the normalization $s(s+1)$ versus $s^2$, and the asymptotic degree and capacity comparisons. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) handles arbitrary fixed slack and sufficiently large order with one fixed actual maximum degree; the example here has two growing degree caps and exact equality. A manuscript for Kun's announced large-order exact claim has not been verified. The supplied smooth core, booked decomposition and quantitative interface limits remain genuine hypotheses.
