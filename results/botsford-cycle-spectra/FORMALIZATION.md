# Lean formalization of the interval-difference count (partial)

The target is the [main theorem](DIFFERENCES.md): $`d(m)=\Theta(2^{m/2})`$, where $`d(m)`$ counts the distinct positive difference sets $`\Delta(A)=\{x-y:x,y\in A,\ x>y\}`$ of subsets $`A`$ of an interval of $`m`$ integers. The module `BotsfordCycleSpectra` proves the lower half, the reduction to inputs with fixed endpoints and the parity-case count. **It does not prove the upper half unconditionally.** The stability estimate and the interval-case count use hypergraph containers, Green's arithmetic removal lemma and the boundary estimate (8). They appear only as named hypotheses. An [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) of both bounds without these hypotheses, outside this module, is recorded separately. It does not prove `StabilityEstimate`.

[Lean source](../../lean/Conjectures/BotsfordCycleSpectra.lean)

## Definitions

* `posDiff A` is $`\Delta(A)`$ for a `Finset ℤ`.
* `d m` is the number of distinct sets `posDiff A` for `A ⊆ Finset.Ico 0 m`. The theorem `dOn_eq_d` shows that every interval of $`m`$ integers gives the same count.
* `g n` is the number of distinct difference sets of subsets of $`\{0,\ldots,n\}`$ that contain both $`0`$ and $`n`$.
* `parityImg n` contains the difference sets of such inputs in which all points but one exceptional point $`x`$ lie in the parity class opposite to $`x`$. This is the family $`\mathcal P_n`$ of the [asymptotic refinement](ASYMPTOTICS.md). There is no restriction on the position of $`x`$.
* `intervalImg n` contains the difference sets of such inputs whose points, after reflection if necessary, all lie in $`[0.49n,n]`$ except $`0`$. This is the family $`\mathcal I_n`$.

## Proved statements

All of these depend only on `propext`, `Classical.choice` and `Quot.sound`.

* `two_pow_half_le_d`: $`2^{\lfloor m/2\rfloor}\le d(m)`$ for every $`m`$. This is the repository's construction: $`0`$ together with an arbitrary subset of the upper half.
* `two_rpow_le_sqrt_two_mul_d` and `two_rpow_isBigO_d`: $`2^{m/2}\le\sqrt2\,d(m)`$ for every $`m`$, so $`2^{m/2}=O(d(m))`$.
* `d_eq_one_add_sum`: $`d(m)=1+\sum_{1\le n\lt m}g(n)`$.
* `d_le_of_span_bound`: if $`g(n)\le C\,2^{n/2}`$ for all $`n\ge1`$, then $`d(m)\le(1+3C)\,2^{m/2}`$ for every $`m`$.
* `d_isTheta_iff_spanBound`: $`d(m)=\Theta(2^{m/2})`$ holds if and only if `SpanBound`, the statement $`g(n)=O(2^{n/2})`$.
* `avoid_card_mul`: if $`L`$ gives $`|L|`$ disjoint pairs $`\{a,a+\delta\}`$ inside $`U`$, then at most $`2^{|U|}(3/4)^{|L|}`$ subsets of $`U`$ contain no whole pair. This is the matching estimate.
* `card_parityImg_le`: $`|\mathcal P_n|\le1216\cdot2^{n/2}`$ for every $`n`$. This follows Section 3 of the written proof. For an exceptional point at distance $`q`$ from the nearer endpoint, either some even difference up to about $`n-q/2`$ is missing, which the matching estimate bounds, or the output is determined by about $`n/2-q/4`$ free positions. Both bounds sum geometrically over $`q`$.
* `spanBound_of_stability_of_intervalCount` and `d_isTheta_of_stability_of_intervalCount` assemble the written proof. With the proved parity count, the hypotheses `StabilityEstimate` and `IntervalCountBound` give `SpanBound` and hence $`d(m)=\Theta(2^{m/2})`$.

**Lean excerpt**

```lean
theorem two_rpow_isBigO_d :
    (fun m : ℕ => (2 : ℝ) ^ ((m : ℝ) / 2)) =O[Filter.atTop] (fun m => (d m : ℝ))

theorem d_isTheta_iff_spanBound :
    (fun m : ℕ => (d m : ℝ)) =Θ[Filter.atTop] (fun m => (2 : ℝ) ^ ((m : ℝ) / 2)) ↔
      SpanBound

theorem card_parityImg_le (n : ℕ) :
    ((parityImg n).card : ℝ) ≤ 1216 * (2 : ℝ) ^ ((n : ℝ) / 2)

theorem d_isTheta_of_stability_of_intervalCount (hS : StabilityEstimate)
    (hI : IntervalCountBound) :
    (fun m : ℕ => (d m : ℝ)) =Θ[Filter.atTop] (fun m => (2 : ℝ) ^ ((m : ℝ) / 2))
```

## What is not covered

* `StabilityEstimate` says that, for some $`\rho>0`$ and $`C`$, all but $`C\,2^{(1/2-\rho)n}`$ outputs of span $`n`$ lie in $`\mathcal I_n\cup\mathcal P_n`$. This is Section 1 of the written proof. It uses the container theorem of Saxton and Thomason, Green's arithmetic removal lemma and an inverse argument. None of these is formalized here.
* `IntervalCountBound` says $`|\mathcal I_n|=O(2^{n/2})`$. This is Section 2, which uses the strict boundary estimate (8) from [the boundary proof](BOUNDARY.md). That estimate also rests on containers.
* The upper half $`d(m)=O(2^{m/2})`$ is therefore conditional on these two propositions. The equivalent span bound `SpanBound` is not proved.
* The module does not formalize the exponential convergence of $`d(m)/2^{m/2}`$, the [decorated boundary bounds](BOUNDARY.md), the [block gluing](BLOCKS.md) or [two-hub](TWO-HUBS.md) bounds, or the graph-theoretic reading of $`d(m)`$ as a count of cycle spectra.

## Checks

The module builds with `lake build Conjectures.BotsfordCycleSpectra` under the default lakefile. It also compiles with `lake env lean -DwarningAsError=true`. It uses no `sorry`, custom axioms or `native_decide`.
