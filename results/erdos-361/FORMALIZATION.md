# Lean formalization of the odd-target theorem

The target is Corollary 2 of the [written proof](PROOF.md), which is [Conjecture 9.4 of Matijasevick, arXiv:2611.17205v1](https://arxiv.org/abs/2611.17205v1). For every fixed $0<c<1$ and all sufficiently large odd $t$, the even numbers up to $\lfloor ct\rfloor$ form the unique largest set of distinct positive integers up to $\lfloor ct\rfloor$ with no subset summing to $t$. Consequently $F(\lfloor ct\rfloor,t)=\lfloor\lfloor ct\rfloor/2\rfloor$, and this size formula also holds at $c=1$.

**Lean status: conditional (partial), not a complete formalization.** Every theorem with $c<1$ assumes one published theorem that Mathlib lacks and that this file does not prove: Freiman's lemma (1959), sparse case. It enters as the explicit hypothesis `hF : FreimanSparseLemma`, and the names of the conditional theorems end in `_of_freimanSparse` to say so. These theorems are therefore not an unconditional kernel proof of Corollary 2 or of Conjecture 9.4. Only the statement at $c=1$ (`F_self_of_odd`) is unconditional.

**Review status.** The written proof has not been independently reviewed (see its [landing page](README.md)). An adversarial check of this Lean file confirmed that it compiles without warnings, uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, states the target faithfully, and that `FreimanSparseLemma` holds on all 7409 qualifying sets with $l\le14$ (so the hypothesis is not vacuous in small cases). That check is not a mathematical review of the written proof.

[Lean source](../../lean/Conjectures/Erdos361OddTarget.lean) (module `Conjectures.Erdos361OddTarget`, namespace `Erdos361OddTarget`).

## Definitions

- `AvoidsSum t A` says that no subset `B ⊆ A` (a `Finset ℕ`, so its elements are distinct) has `∑ b ∈ B, b = t`.
- `F N t` is the supremum of `A.card` over all `A ⊆ Finset.Icc 1 N` with `AvoidsSum t A`. This is the function $F(N,t)$ in the written proof.
- `evens N` is `(Finset.Icc 1 N).filter Even`.
- The cutoff is `⌊c * t⌋₊`, the natural-number floor of the real number $ct$.
- `FreimanSparseLemma` states the following. Let $`A\subseteq\{0,\dots,l\}`$ be a finite set of naturals with $0,l\in A$, and suppose no $d\ne 1$ divides every element of $A$. If $2|A|\le l+2$, then $3|A|\le|A+A|+3$. This is Freiman's $3k-3$ lemma in the case $l\ge 2k-2$.

## Main theorems

**Lean excerpt**

```lean
theorem matijasevick_conjecture_9_4_of_freimanSparse (hF : FreimanSparseLemma) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Odd t →
      F ⌊c * t⌋₊ t = ⌊c * t⌋₊ / 2 ∧
      (evens ⌊c * t⌋₊ ⊆ Icc 1 ⌊c * t⌋₊ ∧ AvoidsSum t (evens ⌊c * t⌋₊) ∧
        (evens ⌊c * t⌋₊).card = F ⌊c * t⌋₊ t) ∧
      ∀ A : Finset ℕ, A ⊆ Icc 1 ⌊c * t⌋₊ → AvoidsSum t A → A.card = F ⌊c * t⌋₊ t →
        A = evens ⌊c * t⌋₊
```

In words, assume Freiman's lemma and fix $0<c<1$. For all sufficiently large odd $t$, the value is $F(\lfloor ct\rfloor,t)=\lfloor\lfloor ct\rfloor/2\rfloor$. The even numbers are an admissible set attaining this value, and every admissible set attaining it equals them. The stronger form `eventually_eq_evens_of_freimanSparse` (same hypothesis) shows that every admissible set of size at least $\lfloor\lfloor ct\rfloor/2\rfloor$ is the set of evens.

**Lean excerpt**

```lean
theorem size_formula_of_freimanSparse (hF : FreimanSparseLemma) (c : ℝ) (hc0 : 0 < c)
    (hc1 : c ≤ 1) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Odd t → F ⌊c * t⌋₊ t = ⌊c * t⌋₊ / 2

theorem F_self_of_odd {t : ℕ} (ht : Odd t) : F t t = t / 2
```

`size_formula_of_freimanSparse` gives the size formula for $0<c\le1$ under the hypothesis, which its proof uses only when $c<1$. `F_self_of_odd` proves the case $c=1$ for every odd $t$ by the complementary-pair argument, without any hypothesis.

The axiom check for all three theorems reports only `propext`, `Classical.choice` and `Quot.sound`.

## Proof route

The proof follows the $q=2$ case of Sections 1–3 of the written proof, with explicit finite inequalities.

1. **Popular midpoints and Roth.** `greedy` and `card_unpopular_le` show that the elements of $A$ that are midpoints of fewer than $h$ pairs number at most $h$ times the size of a 3AP-free set. The proof extracts a 3AP-free set greedily, which replaces the probabilistic deletion in the written proof. Mathlib's `roth_3ap_theorem_nat` then makes this $o(N)$ (`unpopular_small`). The constant $h=2^{J+2}$ depends only on $c$.
2. **Replacement.** `replacement` converts a sum of at most $h$ elements with repetitions, where every repeated summand is popular, into a subset sum of $A$.
3. **Additive core.** Suppose the popular set contains an odd element. Its density then forces its gcd to be $1$. `card_add_dense` proves the dense case of Freiman's lemma by a residue count modulo the maximum, and `dense_iter` iterates doubling. In the sparse case, `core` uses `FreimanSparseLemma` once and then finishes with a pigeonhole step (`mem_add_of_few_missing`), which puts $t$ among the sums with repetition. That contradicts step 2. The written proof uses Lev's interval theorem at this point. The formalization uses Freiman's lemma instead, as a hypothesis.
4. **Complementary pairs.** Step 3 shows that $A$ contains nearly all even numbers. If $A$ also contained an odd $x$, `rep` would write $(t-x)/2$ as a sum of distinct halves of even elements of $A$. That is the observation (2) of the written proof. Hence $A$ contains only even numbers, and the size bound forces $A$ to be exactly the set of evens.
5. `eq_evens_of_finite_of_freimanSparse` combines steps 2–4 under explicit finite hypotheses on $N$ and $t$. `eventually_eq_evens_of_freimanSparse` derives these hypotheses for large $t$ from $N\le ct<N+1$.

## What is not covered

- Freiman's lemma in the sparse case is assumed, not proved. Discharging `FreimanSparseLemma` would make the results for $c<1$ unconditional. The Lev–Smeliansky proof (Acta Arith. 70, 1995) reduces modulo the largest element and applies Kneser's theorem, which Mathlib lacks. Freiman's original argument (1959; *Foundations of a structural theory of set addition*, 1973) and the account in Nathanson, *Additive Number Theory: Inverse Problems and the Geometry of Sumsets* (GTM 165, 1996), Chapter 1, are reported to be elementary inductions that do not use Kneser's theorem. We did not obtain or check those texts, so a Kneser-free route probably exists and could be formalized. Removing the largest element and applying the lemma to the rest is not enough by itself, even after reflecting $A$ to $l-A$: an exhaustive search for $l\le18$ found sets where neither choice yields the extra sums the induction needs. Any formal proof must follow the published argument more closely.
- Theorem 1 of the written proof is not formalized. This covers a general least nondivisor $q$, the uniform range $(q-1+\eta)N\le t\le N(\log N)^2$ with $\eta=\exp(-a(\log N)^{1/9})$, the Bloom–Sisask bound, the classification of maximizers for $q\ge3$, and the complementary-cutoff formula. The consequences for the original Erdős–Graham question and the link with Conlon–Fox–Pham are not formalized either.
- The proof constructs $T$ using Mathlib's bound in the corners theorem. No numerical threshold is evaluated.
