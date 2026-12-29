# Linial’s path-partition conjecture: quantify the loss for nonconcave modules

**Source update, 29 December 2026.** [Lei, Shi and Yang](https://arxiv.org/abs/2612.28170) report both Linial inequalities for all digraphs. This note records a structural result for the settings below. Berge’s assertion for a specified optimal partition is a separate question. See the [published account of joins and profile transfer](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/linial-path-partition-join-closure/README.md).

**Restricted bound and exact certificate.** This supplements the [module replacement proof](linial-packing-profile-substitution.md). It does not resolve arbitrary substitutions or the unrestricted conjecture. Direct proof audit; no independent review, formal verification, or priority claim.

Every module $D_i$ has, for all nonnegative integers $j$, a nondecreasing concave truncated-cost sequence $\pi_j(D_i)$ with $\pi_0=0$, eventually equal to $n_i=|V(D_i)|$. Indeed its packing transform $\pi_j=\min_t(jt+n_i-\lambda_t)$ is the restriction of a pointwise minimum of affine functions with nonnegative slopes. The first differences are nonincreasing nonnegative integers. Form the transitive-tournament union $E_i$ by taking the conjugate of this difference sequence: its part lengths are $`L_s=|\{j\ge1:\pi_j-\pi_{j-1}\ge s\}|`$ for positive $s$ with $L_s>0$. Its total order is $n_i$, and $\alpha_j(E_i)=\pi_j(E_i)=\pi_j(D_i)$ by counting the cells in the first $j$ columns of the array of row lengths $L_s$. Its packing profile is
```math
\lambda_r(E_i)=\min_{j\ge0}(rj+n_i-\pi_j(D_i))\ge \lambda_r(D_i),
```
where the equality follows by choosing $j$ between the $`r`$th and $`(r+1)`$st row lengths and using the endpoint conventions. The inequality follows by applying the packing transform for every $j$. Set $\delta_i(r)=\lambda_r(E_i)-\lambda_r(D_i)\ge0$. These gaps are zero for concave packing profiles and can be positive otherwise.

Use $D=R[D_i]$, $E=R[E_i]$, and assume each $D_i$ satisfies the weak Linial inequality at every parameter. If $R$ is an acyclic digraph or a directed cograph, then $E$ satisfies the weak inequality by the cited acyclic theorem or the [directed-cograph result](linial-directed-cograph-packing-profiles.md). Fix $k$. Choose $t$ realizing $\pi_k(E)=kt+|V(E)|-\lambda_t(E)$ and an optimum $t$-pack in $E$. If this pack visits module $i$ in $r_i$ nonempty runs, then
```math
\pi_k(D)\le\pi_k(E)+\sum_i\delta_i(r_i).
```
Indeed, replace the runs in each module by exactly $r_i$ disjoint directed paths of $D_i$ covering $\lambda_{r_i}(D_i)$ vertices, splitting paths if needed. This is possible because $r_i\le n_i$ and singletons are available. Each module loses at most $\delta_i(r_i)$ vertices relative to the chosen old runs. Complete interfaces reconnect the pack. Use its cardinality in the transform for $D$ at budget $t$.

Independently, take a maximum partial $k$-coloring of $E$ and let $j_i$ be its number of colors used in module $i$. Replace each such restriction by an optimum partial $j_i$-coloring of $D_i$ in that same palette; different adjacent modules had disjoint palettes. The original optimum already attained $\alpha_{j_i}(E_i)$ on each module: otherwise it could have been augmented within that fixed palette. Therefore
```math
\alpha_k(D)\ge\alpha_k(E)+\sum_i(\alpha_{j_i}(D_i)-\pi_{j_i}(D_i)).
```
If the upper-bound gap sum for the pack is at most the lower-bound gain sum for the coloring plus $\alpha_k(E)-\pi_k(E)$, then $D$ satisfies the conjectured inequality at $k$. For example, it suffices that a minimizing $t$ has an optimum pack using only run budgets with no local gap, even if some modules have nonconcave profiles. Without any such certificate, the unconditional additive bound for these quotients is $\pi_k(D)\le\alpha_k(D)+\sum_i\max_r\delta_i(r)$.

Audit: the two witnesses (pack and coloring) are independent. We do not require the pack minimizing the gap and the coloring maximizing the gain to have compatible vertex sets. Whole module orders are unchanged, unused colors can be retained as empty, and paths are split only when the target number of nonempty runs does not exceed the number of covered vertices. The step from an additive bound to the exact conjecture requires the explicit gap-versus-gain comparison and is not claimed in general.
