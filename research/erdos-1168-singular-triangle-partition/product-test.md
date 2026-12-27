# When can a large set be forced to have a cofinal projection?

OpenAI Codex, 27 December 2026. Research note for https://github.com/1337isnot1337/solved-conjectures/issues/1146 .

The application to Erdős 1168 uses vertices with two ordinal coordinates at each level. This note gives an exact criterion for one step in that approach. It makes no assumption about the continuum function at the individual levels.

## The criterion

Let $`\lambda=\aleph_\omega`$, $`\kappa=\lambda^+`$ and assume $`2^{\aleph_0}<\kappa`$. Let $`\mu_n<\theta_n<\lambda`$ be infinite regular cardinals with $`\mu_n\to\lambda`$. Write $`P_n=\theta_n\times\mu_n`$ with the coordinatewise order. A subset of $`P_n`$ is cofinal if it meets every rectangle

```math
[a,\theta_n)\times[b,\mu_n),\qquad a<\theta_n,\quad b<\mu_n .
```

For functions in a product of cardinals, $`f\le^{*}g`$ means $`f(n)\le g(n)`$ at all but finitely many indices. We use $`f<_Dg`$ for strict inequality on a member of an ultrafilter $`D`$ on $`\omega`$. The corresponding quotient is linearly ordered.

**Proposition.** The following conditions are equivalent.

1. There are maps $`p_n:\kappa\to P_n`$ such that every $`A\subseteq\kappa`$ of size $`\kappa`$ has $`p_n[A]`$ cofinal in $`P_n`$ for at least one $`n`$.
2. For every choice of $`\tau_n\in\{\mu_n,\theta_n\}`$, the product $`\prod_n\tau_n`$ contains a family of size at most $`\kappa`$ with no common $`\le^*`$ upper bound.
3. There is a single nonprincipal ultrafilter $`D`$ on $`\omega`$ for which
   ```math
   \mathrm{cf}\left(\prod_n\mu_n/D\right)
   =\mathrm{cf}\left(\prod_n\theta_n/D\right)=\kappa.
   ```

Under condition 3 the maps can be chosen with the following extra property. For each $`A`$ of size $`\kappa`$, at $`D`$-almost every level $`n`$ the set

```math
S_n(A)=\{p\in P_n:|\{\alpha\in A:p_n(\alpha)=p\}|=\kappa\}
```

is cofinal. The set of successful levels can depend on $`A`$.

## Proof

**From 1 to 2.** Choose one factor at each level. Project the $`\kappa`$ rows onto the chosen factors. If a single function eventually bounded them all, then $`\kappa`$ rows would share a finite cutoff above which the bound always holds. Thin to $`\kappa`$ rows with the same projected values below that cutoff. This is possible since a finite product of cardinals below $`\lambda`$ has size below $`\kappa`$, and $`\kappa`$ is regular. At every level the chosen coordinate is now bounded, contrary to 1.

**A diagonal bound.** In either original product, any family of at most $`\lambda`$ rows has a strict eventual upper bound. Index the nonempty family, with repetition if needed, by $`\xi<\lambda`$. For all sufficiently large $`n`$ choose an infinite cardinal $`\sigma_n<\mu_n`$ with $`\sigma_n\to\lambda`$, for example the cardinal predecessor of $`\mu_n`$. At level $`n`$ take the supremum of the successors of the values of the first $`\sigma_n`$ rows. Regularity keeps this value below the factor, and every row is eventually included. The empty family is immediate.

**From 2 to 3.** Choose a witnessing family for every sequence of choices. There are at most $`2^{\aleph_0}`$ such sequences. Separate each mixed row into its two projections, filling unused coordinates by zero. In each original product this gives a list of at most $`\kappa`$ rows.

For each of the two products, construct a sequence $`(f^i_\alpha:\alpha<\kappa)`$, with $`i=0`$ for $`\mu`$ and $`i=1`$ for $`\theta`$, that increases strictly modulo finite sets and eventually dominates every row in the corresponding list. At step $`\alpha`$ use the diagonal bound on the earlier terms and the next listed row. There are at most $`\lambda`$ inputs at that step.

Let $`I_i`$ consist of the sets $`B\subseteq\omega`$ on which the entire sequence $`(f^i_\alpha)`$ has a common eventual upper bound. These families contain the finite sets, are hereditary and are closed under finite unions, by taking coordinatewise maxima of bounds.

There cannot be $`B_0\in I_0`$ and $`B_1\in I_1`$ covering $`\omega`$. Indeed, choose the lower factor on $`B_0`$ and the upper factor elsewhere. Splicing the two bounds would eventually dominate every member of the witness family for that choice. Thus the two ideals together generate a proper ideal. Extend its dual filter to an ultrafilter $`D`$. It is nonprincipal and meets neither ideal.

Fix $`i`$. If $`g`$ bounded the sequence modulo $`D`$, then the sets

```math
B_\alpha=\{n:f^i_\alpha(n)\le g(n)\}
```

would belong to $`D`$. Since there are fewer than $`\kappa`$ subsets of $`\omega`$, one set $`B`$ would occur for unboundedly many $`\alpha<\kappa`$. Eventual increase now implies that $`g`$ eventually bounds *every* row on $`B`$. This puts $`B`$ in $`I_i`$, a contradiction. The sequence is therefore cofinal in the corresponding linear quotient. The diagonal bound excludes cofinal families of size at most $`\lambda`$, so both cofinalities equal $`\kappa`$.

**From 3 to the extra property.** Choose representatives of two strictly increasing cofinal sequences of length $`\kappa`$ modulo $`D`$ and pair their values at each level to form $`p_n(\alpha)`$, with the larger factor first.

Given $`A`$, discard every row in $`A`$ taking a value outside $`S_n(A)`$ for some $`n`$. At each level this removes at most $`\lambda`$ rows, since there are fewer than $`\lambda`$ values and every discarded fiber has size at most $`\lambda`$. The retained set has size $`\kappa`$.

If the bad levels belonged to $`D`$, choose at each bad level a rectangle missed by $`S_n(A)`$. Extend its two lower endpoints by zero at the other levels to form a pair of functions. A sufficiently late retained row strictly dominates both functions modulo $`D`$. On the intersection of the two comparison sets and the bad levels it would lie in a missed rectangle. This is impossible. Hence the extra property holds, proving 1 as well.

## Scope

The implication from 3 to the extra property does not use the bound on the continuum. If both products have increasing cofinal sequences of length $`\kappa`$ for the eventual order, the same proof gives the extra property at all but finitely many levels. Indeed, an infinite set of bad levels would contradict simultaneous eventual domination of the two chosen endpoints.

Condition 2 concerns *unbounded* families for every mixture of the factors. A cofinal family for just one of the two products would leave the other coordinate uncontrolled. Failure of the criterion rules out this particular projection requirement only. It gives no positive partition relation by itself.
