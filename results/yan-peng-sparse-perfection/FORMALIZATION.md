# Lean formalization of sparse Lagrangian perfection

[Result](README.md) · [Proof](PROOF.md) · [Embedding lemma](PACKING.md) · [Lean source](../../lean/Conjectures/YanPengSparsePerfection.lean)

The module `Conjectures.YanPengSparsePerfection` proves the main theorem of this result and Yan and Peng's Conjecture 1.12. It uses no `sorry` and no custom axioms. Both final theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. No published result enters as a hypothesis. The local lemma, the switching coupling for random injections, compactness of the simplex and the first-order condition at a maximizer are all proved in the development.

## Definitions

The definitions are in [`Basic.lean`](../../lean/Conjectures/YanPengSparsePerfection/Basic.lean).

- `IsUniform r G` says that every edge of `G : Finset (Finset V)` has exactly $`r`$ vertices.
- `lagPoly r G x` is $`r!\sum_{e\in G}\prod_{i\in e}x_i`$. `lagrangian r G` is its supremum over the probability simplex `simplex V`, so it is the normalized Lagrangian $`\Lambda(G)`$ of [PROOF.md](PROOF.md).
- `Embeds F G`, for a pattern `F` on `Fin t`, asks for an injective vertex map taking every edge of `F` to an edge of `G`. Isolated vertices of `F` must also be mapped injectively.
- `lagrangianDensity r t F` is the supremum of `lagrangian r G` over all $`r`$-uniform `G` on some `Fin n` with `¬ Embeds F G`. This is $`\pi_\lambda(F)`$.
- `IsLagrangianPerfect r t F` says `lagrangianDensity r t F = lagrangian r (complete r (t - 1))`, where `complete r q` is the complete $`r`$-graph on $`q`$ vertices.
- `dval r q` is $`d_q=(q)_r/q^r`$.

## Main theorems

`yan_peng_sparse_perfection` is the theorem of the [README](README.md). For fixed $`r\ge3`$ there are $`c>0`$ and $`t_0`$ such that every $`r`$-uniform `F` on $`t\ge t_0`$ vertices with at most $`c\,t^{r/(r-1)}`$ edges is Lagrangian-perfect. Its density equals $`d_{t-1}`$. The exponent is the real power `(r : ℝ) / (r - 1)`.

**Lean excerpt**

```lean
theorem yan_peng_sparse_perfection (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ F : Finset (Finset (Fin t)),
      IsUniform r F → (F.card : ℝ) ≤ c * (t : ℝ) ^ ((r : ℝ) / (r - 1)) →
      IsLagrangianPerfect r t F ∧ lagrangianDensity r t F = dval r (t - 1)
```

`yan_peng_conjecture_1_12` is [Yan and Peng's Conjecture 1.12](https://arxiv.org/pdf/2209.13250v1#page=5). For $`r\ge3`$ and all sufficiently many edges $`m`$, every $`r`$-graph with $`m`$ edges on $`t\ge(r-1)m+1`$ vertices is Lagrangian-perfect.

**Lean excerpt**

```lean
theorem yan_peng_conjecture_1_12 (r : ℕ) (hr : 3 ≤ r) :
    ∃ m₀ : ℕ, ∀ t : ℕ, ∀ F : Finset (Finset (Fin t)), IsUniform r F → m₀ ≤ F.card →
      (r - 1) * F.card + 1 ≤ t → IsLagrangianPerfect r t F
```

## How the proof is organized

The Lean proof follows the written argument. It chooses its own constants, which the statement quantifies existentially.

- [`Lagrange.lean`](../../lean/Conjectures/YanPengSparsePerfection/Lagrange.lean) proves that a maximizer exists and that its links are at least $`\Lambda(G)`$ on the support. It proves the clique bound $`\Lambda\le d_q`$ for support size $`q`$ and computes $`\Lambda(K_q)=d_q`$. `perfect_of_link_criterion` reduces perfection to the link criterion.
- [`Extraction.lean`](../../lean/Conjectures/YanPengSparsePerfection/Extraction.lean) proves the extraction step. A weighting with at least $`t`$ positive entries and every link at least $`d_{t-1}`$ yields a host set $`T`$ with $`|T|\ge t`$ and at most $`A(|T|-t+1)t^{r-2}`$ missing $`r`$-sets. The proof uses independent sampling, as in [PROOF.md](PROOF.md).
- [`Greedy.lean`](../../lean/Conjectures/YanPengSparsePerfection/Greedy.lean), [`Injection.lean`](../../lean/Conjectures/YanPengSparsePerfection/Injection.lean), [`LLL.lean`](../../lean/Conjectures/YanPengSparsePerfection/LLL.lean) and [`Finish.lean`](../../lean/Conjectures/YanPengSparsePerfection/Finish.lean) prove the three steps of the [embedding lemma](PACKING.md). These are the greedy clique start, the deletion of heavily loaded images, and the local lemma with negative dependence via swaps. The union-bound case is also covered. `embed_main` in [`Embedding.lean`](../../lean/Conjectures/YanPengSparsePerfection/Embedding.lean) combines them with explicit asymptotic hypotheses.

The Lean embedding lemma normalizes missing-set weights by $`N^{r-|S|}`$ rather than by binomial coefficients. It therefore uses the potential base $`8r`$ in place of $`8`$, with $`\varepsilon=1/(8r\cdot r^r2^r)`$. The local lemma is proved in a counting form for events whose neighbour weights sum to at most $`1/4`$.

## What is not covered

The formalized link criterion requires every link to be at least $`d_{t-1}`$. The written criterion allows a slack of $`t^{-2}`$. The theorem does not need the slack. Sections 4 and 5 of [PROOF.md](PROOF.md) are not formalized: the second value $`\Lambda(K_{t-1}-e)`$ and the optimality of the exponent. Neither are the uniqueness of the extremal weighting or the results of [EXTENSIONS.md](EXTENSIONS.md).

The main theorem and Conjecture 1.12 are fully verified. The claims that the exponent is optimal and the value for the second-best host are not. The catalogue entry should therefore carry the partial Lean verification label (🟡), unless it is scoped to the main theorem and Conjecture 1.12 alone.
