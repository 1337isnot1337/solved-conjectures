# Lean formalization of the Brown–Cameron stability bounds

The [Lean development](../../lean/Conjectures/BrownCameronStability.lean) formalizes the complete written theorem of this result and the repository's proof of it. Its supporting files are in [the module directory](../../lean/Conjectures/BrownCameronStability/). Nothing is assumed: no external probabilistic theorem enters as a hypothesis, and the build reports only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Main statement

The final theorem is `BrownCameronStability.brown_cameron_stability`. Its two components are `limsup_prob_hasRootRePos_ge` and `limsup_prob_notLogConcave_ge`.

**Lean excerpt**

```lean
theorem brown_cameron_stability (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 - Real.exp (-(1 - p) ^ 2) ≤
        limsup (fun n => gnpProb n p (fun G => HasRootRePos G)) atTop ∧
      1 - Real.exp (-(1 - p)) ≤
        limsup (fun n => gnpProb n p (fun G => NotLogConcave G)) atTop
```

In words: for every fixed $`0\lt p<1`$,

```math
\limsup_{n\to\infty}\mathop{\mathrm{Pr}}\big(I_G\text{ has a zero with positive real part}\big)\ge 1-e^{-(1-p)^2},\qquad
\limsup_{n\to\infty}\mathop{\mathrm{Pr}}\big(\text{the coefficients of }I_G\text{ are not log-concave}\big)\ge 1-e^{-(1-p)}.
```

The `limsup` is Mathlib's `Filter.limsup` on the real numbers. The proof supplies the required boundedness, since each probability lies in $[0,1]$. The theorems `frequently_prob_hasRootRePos_ge` and `frequently_prob_notLogConcave_ge` give the elementary form: for every $`\varepsilon>0`$ there are infinitely many $n$ with probability at least the bound minus $\varepsilon$.

## What the definitions model

- `gnpProb n p A` is the probability of the event `A` under $G(n,p)$. It is the sum over all of Mathlib's `SimpleGraph (Fin n)` of the weight $`p^{|E|}(1-p)^{\binom n2-|E|}`$, with $`|E|`$ given by `G.edgeFinset.card`. This is the labelled model with independent edges.
- `indepCount G j` is the number of independent $j$-sets, `(G.indepSetFinset j).card`, using Mathlib's `SimpleGraph.IsNIndepSet`.
- `indepPoly G` is $`I_G(z)=\sum_{j=0}^{n} i_j(G)z^j`$ as a real polynomial. Because $`i_j(G)=0`$ for $j>n$, its coefficients are exactly the counts (`coeff_indepPoly`).
- `HasRootRePos G` states that some complex $z$ has `aeval z (indepPoly G) = 0` and $`\mathop{\mathrm{Re}}\,z>0`$.
- `NotLogConcave G` states that $`i_j^2<i_{j-1}i_{j+1}`$ for some $`j\ge1`$. This contradicts log-concavity under each of the usual definitions.

## The proof steps formalized

1. **Deterministic root obstruction** (`coeff_ineq_of_closedLeftRoots`, file `RootObstruction.lean`). For a real polynomial of degree $`k\ge3`$ with positive leading coefficient and every complex zero in the closed left half-plane, $`a_ka_{k-3}\le a_{k-1}a_{k-2}`$. The proof splits off a factor $`X-r`$ with $`r\le0`$ or a quadratic $`X^2-2\,\mathop{\mathrm{Re}}(z)X+|z|^2`$, and shows that the inequality for the reversed polynomial is preserved under multiplication. `exists_root_re_pos_of_coeff_lt` is the contrapositive used in the main proof.
2. **Product probability space** (`Model.lean`). Outcomes are edge indicators on the unordered pairs of distinct vertices. `toGraph` is a bijection onto `SimpleGraph (Fin n)` that carries the product weight to the $G(n,p)$ weight (`gnpProb_eq`). The file proves independence of disjoint edge sets (`pr_absent_and`), the exact first and second moments of the independent-set counts, Markov's and Chebyshev's inequalities, and the bound $`\mathop{\mathrm{E}}X_h^2\le\mu_h^2+\mu_h+D_h`$. Here $D_h$ is the sum over ordered pairs of distinct $h$-sets that share at least two vertices.
3. **Avoidance recursion** (`pr_X_eq_zero_le`). The written proof's Janson-type step is proved directly, not assumed: $`\mathop{\mathrm{Pr}}(X_k=0)\le(1-s)^{M}+D_k`$ with $`s=q^{\binom k2}`$ and $`M=\binom nk`$. Since $`(1-s)^M\le e^{-\mu_k}\le e^{-\lambda}`$, this gives the upper bound on $`\mathop{\mathrm{Pr}}(X_k=0)`$ that the argument needs.
4. **Overlap estimates** (`D_le`, `term_small`, `term_large`, `D_le_simple` in `Bounds.lean`). These group $D_h$ by intersection size and apply the small-overlap and large-overlap geometric bounds of the written proof.
5. **Threshold tuning** (`nk`, `nk_lower`, `nk_upper` in `Threshold.lean`). The order $`n_k`$ is the least $`n\ge k`$ with $`\mu_k(n)\ge\lambda`$. With $`q=\rho^4`$, the file proves $`c\,k\le n_k\rho^{2(k-1)}\le C\,k`$.
6. **Eventual estimates and assembly** (`Asymptotics.lean`, `Assembly.lean`). These cover the exact consecutive-mean ratios, $`\mu_k(n_k)\to\lambda`$ from both sides, $`\mu_{k+1}\to0`$, $`\mu_{k-j}\to\infty`$, $`D_k\to0`$ and $`D_{k-j}/\mu_{k-j}^2\to0`$. They also give the Hurwitz and log-concavity quotient limits $`\lambda/q^2`$ and $`\lambda/q`$, and the union bound. The results are `ev_pr_hurwitz` and `ev_pr_lc`: for fixed $`\lambda<q^2`$ (respectively $`\lambda<q`$) and $`\delta>0`$, eventually in $k$ the good event has probability at least $`1-e^{-\lambda}-\delta`$ at order $`n_k`$. The top-level file takes the supremum over $\lambda$.

## Scope

The module covers both assertions of the main theorem in [the result page](README.md), for every fixed $`0\lt p<1`$, in the labelled $G(n,p)$ model. Like the written proof, it proves subsequential lower bounds and claims no limit. It does not formalize the unlabelled and connected-graph transfer in the "Counting convention" paragraph of [the proof](PROOF.md), stated there for $p=1/2$. It also does not formalize the separate claim that the conjecture's sector contains no point of the open right half-plane, which is elementary and not part of the stated theorem. The numerical checks in `verify.py` and `verify_z3.py` are not used.

Build: `lake build Conjectures.BrownCameronStability` (Lean 4.35.0, Mathlib v4.35.0).
