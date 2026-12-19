# Lean formalization of the vanishing exponent theorem

The module [`ChaeLeeLargeOrder`](../../lean/Conjectures/ChaeLeeLargeOrder.lean) formalizes the theorem of the [written proof](PROOF.md) with the repository's own argument. It has no `sorry`, no custom axioms and no external hypotheses. Each main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## What the definitions model

Groups are arbitrary finite additive commutative groups `G` with `[AddCommGroup G] [Fintype G] [DecidableEq G]`. Torsion of every order is allowed. The $k$-fold sumset $kA$ is Mathlib's pointwise `k • A` for `A : Finset G`. It is the set of sums of exactly $k$ elements of $A$ with repetitions, and `0 • A = {0}`. The empty root `A = ∅` is allowed. The threshold $f_k(G)$ is not introduced as a supremum. Statements about it are phrased through the defining property: every `S` with `Fintype.card G - f ≤ S.card` equals `k • A` for some `A`.

## Main statements

`ChaeLeeLargeOrder.selection_lemma` is display (2). Let $b,L\ge2$, $k\ge b^L$, $\lambda=(1-1/b)^2$ and $N=\lvert kA\rvert$. In any abelian group, every finite $A$ contains $B$ with $\lvert B\rvert\le k\lceil 4kN^{1/L}\rceil$ and $\lvert kB\rvert\ge\frac34N^\lambda$.

**Lean excerpt**

```lean
theorem selection_lemma (b L k : ℕ) (hb : 2 ≤ b) (hL : 2 ≤ L) (hk : b ^ L ≤ k) (A : Finset G) :
    ∃ B ⊆ A, B.card ≤ k * ⌈4 * k * ((k • A).card : ℝ) ^ ((1 : ℝ) / L)⌉₊ ∧
      (3 / 4 : ℝ) * ((k • A).card : ℝ) ^ ((1 - 1 / (b : ℝ)) ^ 2) ≤ ((k • B).card : ℝ)
```

`ChaeLeeLargeOrder.main_theorem` is the theorem. Let $b,L\ge2$, $k\ge b^L$ and $1/L+1-\lambda\lt1$. Then there is $n_0$, depending on $b,L,k$, with the following property. Every finite abelian group of order $n\ge n_0$ has a set $S$ that misses at most $42k^2n^{1/L+1-\lambda}\log(2n)$ points and is not $kA$ for any $A$. The written $O(\cdot)$ is made explicit with the absolute constant $42$.

**Lean excerpt**

```lean
theorem main_theorem (b L k : ℕ) (hb : 2 ≤ b) (hL : 2 ≤ L) (hk : b ^ L ≤ k)
    (he : 1 / (L : ℝ) + 1 - (1 - 1 / (b : ℝ)) ^ 2 < 1) :
    ∃ n₀ : ℕ, ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G],
      n₀ ≤ Fintype.card G →
      ∃ S : Finset G,
        ((Finset.univ \ S).card : ℝ) ≤
          42 * (k : ℝ) ^ 2 * (Fintype.card G : ℝ) ^ (1 / (L : ℝ) + 1 - (1 - 1 / (b : ℝ)) ^ 2) *
            Real.log (2 * Fintype.card G) ∧
        ∀ A : Finset G, k • A ≠ S
```

`ChaeLeeLargeOrder.threshold_lt` restates this as $f_k(G)\lt 42k^2n^{1/L+1-\lambda}\log(2n)$.

`ChaeLeeLargeOrder.exponent_tends_to_zero` is the conjecture stated before Chae–Lee Conjecture 5.1. For every $\epsilon>0$ there is $k_0$ such that for every fixed $k\ge k_0$, every finite abelian group of sufficiently large order $n$, depending on $k$ and $\epsilon$, has $f_k(G)\le n^\epsilon$.

**Lean excerpt**

```lean
theorem exponent_tends_to_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ n₀ : ℕ, ∀ (G : Type u) [AddCommGroup G] [Fintype G]
      [DecidableEq G], n₀ ≤ Fintype.card G →
      ∀ f : ℕ, (∀ S : Finset G, Fintype.card G - f ≤ S.card → ∃ A : Finset G, k • A = S) →
        (f : ℝ) ≤ (Fintype.card G : ℝ) ^ ε
```

`ChaeLeeLargeOrder.exponent_quantitative` is the quantitative bound $(1+o(1))\log\log k/\log k$. For every $\delta>0$ there is $k_0$ such that for every fixed $k\ge k_0$ and every sufficiently large $n$, every group of order $n$ has $f_k(G)\le n^{(1+\delta)\log\log k/\log k}$. This is an equivalent reformulation of the upper limit in [PROOF.md](PROOF.md), $\limsup_{n\to\infty}\max_{\lvert G\rvert=n}\log(1+f_k(G))/\log n\le(1+o(1))\log\log k/\log k$, written with explicit quantifiers; the $o(1)$ slack is absorbed into $\delta$. It is not a verbatim transcription. As in the proof, it uses $b=\lceil\log k\rceil$ and $L=\lfloor\log k/\log b\rfloor$ (`good_parameters`).

## Proof components

* `han` proves Han's inequality for finite sets of functions, by induction on coordinates. It uses a generalized Hölder inequality, `holder_sum_prod`, derived from weighted AM–GM. Together with the lexicographically minimal representing tuples `lexMinReps`, it gives `card_succ_nsmul_pow_le`: $\lvert(h+1)A\rvert^h\le\lvert hA\rvert^{h+1}$. Iterating gives `card_nsmul_pow_le`: $\lvert kA\rvert^p\le\lvert pA\rvert^k$ for $1\le p\le k$, which is equation (1). The written proof derives (1) from the entropy chain rule. Han's inequality is its combinatorial counterpart for the same canonical tuples.
* `greedy` gives the greedy translates and inequality (3). `chainY` and `chainC` form the chain $`Y_0=\{0\}`$, $Y_{h+1}=Y_h+C_h$. `exit_bound` is the first-exit estimate (4) in counted form. `averaging` reuses the interval for $\ell$ blocks and averages over a common draw of offsets.
* `card_small_subsets_le` gives the $(n+1)^M$ count. `exists_hitting_set` is the union bound over random samples, written as counting over tuples in `Fin h → G`. `exists_nonrep_of_budget` is Section 3: once $h\le n/2$, the set $G\setminus T$ is not a $k$-fold sumset.
* `eventually_le_rpow` and `budgetH_le` give the asymptotic estimates showing $h=o(n)$.

## Coverage

All conclusions of the written theorem are formalized: the selection lemma, the theorem for fixed $b,L,k$, the vanishing exponent and the quantitative $(1+o(1))\log\log k/\log k$ bound. The optimal exponent at fixed $k$ is not claimed, as in the written proof. The finite replay script `check_selection.py` is not part of the formalization.

Build: `lake build Conjectures.ChaeLeeLargeOrder` under the pinned toolchain. The module is imported by `lean/Conjectures.lean` and checked by `scripts/verify_lean.sh`.
