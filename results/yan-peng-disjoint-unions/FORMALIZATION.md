# Lean formalization of the disjoint-union theorem

The module proves Theorem 1 of the [written proof](PROOF.md), the splitting theorem behind it, the description of equality and the corollary of Section 7. Fix $`r\ge3`$ throughout.

## Definitions

A hypergraph is a finite set of finite subsets of a finite vertex type. `IsUniform r G` says that every edge has $`r`$ vertices.

- `lagPoly r G x` is $`r!\sum_{e\in G}\prod_{i\in e}x_i`$, and `lagrangian r G` is its supremum over the probability simplex. This is $`r!\lambda(G)`$ in the usual notation.
- `Embeds F G` asks for an injection of all vertices of $`F`$, isolated ones included, that sends edges to edges.
- `lagrangianDensity r F` is the supremum of `lagrangian r G` over all finite $`r`$-graphs $`G`$ in which $`F`$ does not embed. Hosts have vertex set `Fin n` with $`n`$ arbitrary.
- `IsLagrangianPerfect r F` says that this density equals the Lagrangian of the complete $`r`$-graph on one vertex fewer than $`F`$.
- `disjointUnion F₁ F₂` lives on the disjoint sum of the two vertex types.
- `dval r q` is $`(q)_r/q^r`$. The lemma `lagrangian_complete` proves that it is the Lagrangian of the complete $`r`$-graph on $`q`$ vertices.

The definitions of uniformity, the Lagrangian and the Lagrangian density follow the repository's [`YanPengSparsePerfection`](../../lean/Conjectures/YanPengSparsePerfection.lean) module, which formalizes the sparse-perfection theorem. Patterns here live on an arbitrary finite type instead of `Fin t`. The clique bound and the basic facts about `dval` are adapted from that module and restated in this namespace, so nothing is imported from it.

## Theorems

**Main theorem.** `YanPengDisjointUnions.disjoint_union_lagrangian_perfect`: there is $`N_0`$, depending on $`r`$ only, such that the disjoint union of any two Lagrangian-perfect $`r`$-graphs of orders $`a,b\ge r`$ with $`a+b\ge N_0`$ is Lagrangian-perfect, and its density is

```math
\frac{(a+b-1)_r}{(a+b-1)^r}.
```

No condition relates the two orders, so one of them may stay bounded.

**Lean excerpt**

```lean
theorem disjoint_union_lagrangian_perfect (r : ℕ) (hr : 3 ≤ r) : ∃ N₀ : ℕ,
    ∀ (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (F₁ : Finset (Finset α)) (F₂ : Finset (Finset β)),
      IsUniform r F₁ → IsUniform r F₂ → r ≤ Fintype.card α → r ≤ Fintype.card β →
      N₀ ≤ Fintype.card α + Fintype.card β →
      IsLagrangianPerfect r F₁ → IsLagrangianPerfect r F₂ →
      IsLagrangianPerfect r (disjointUnion F₁ F₂) ∧
        lagrangianDensity r (disjointUnion F₁ F₂) =
          ((Fintype.card α + Fintype.card β - 1).descFactorial r : ℝ) /
            ((Fintype.card α + Fintype.card β - 1 : ℕ) : ℝ) ^ r
```

**Splitting.** `YanPengDisjointUnions.splitting` is Theorem 2. Let $`a,b\ge r`$, let $`N=a+b-1`$ be at least a threshold depending on $`r`$ only, and let $`x`$ be an optimal weighting of an $`r`$-graph whose value is at least $`(N)_r/N^r`$. Either $`x`$ is uniform on an $`N`$-vertex clique, or its support contains disjoint sets $`A,B`$ such that the edges inside $`A`$ have Lagrangian greater than `dval r (a - 1)` and those inside $`B`$ greater than `dval r (b - 1)`.

**Equality.** `YanPengDisjointUnions.disjoint_union_extremal`: let two perfect patterns have orders $`a,b\ge r`$ with $`a+b`$ at least a threshold depending on $`r`$ only, and let $`N=a+b-1`$. If a finite $`r`$-uniform host avoids their disjoint union and has an optimal weighting of value at least $`(N)_r/N^r`$, then that weighting is uniform on an $`N`$-vertex clique of the host. The patterns are not assumed to be $`r`$-uniform here, because the proof does not use it.

**Small component.** `YanPengDisjointUnions.small_component_lagrangian_perfect` is the corollary of Section 7. There are $`\varepsilon>0`$ and $`b_0`$ such that the union of an arbitrary $`r`$-graph of order $`a\ge1`$ and a perfect one of order $`b\ge b_0`$ is perfect whenever $`a`$ and the maximum degree of the first are at most $`\varepsilon b`$.

## Differences from the written argument

The case division and the second-order estimates follow the written proof. Sequences of counterexamples are replaced by explicit choices of constants. In Sections 4 to 6 the random choices are replaced by functionals with a linear upper bound along two-coordinate exchanges. Section 7 uses finite weighted sums over all placements and an elementary form of the local lemma, as in the text.

## Coverage

The formalization covers Theorems 1 and 2, the equality statement and the corollary of Section 7. No external theorem is assumed. The thresholds $`N_0`$, $`b_0`$ and $`\varepsilon`$ are existential, and no numerical values are given. The literature claims in the [audit](AUDIT.md) and the finite checks in `check.py` are outside the formalization. The four theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/YanPengDisjointUnions.lean), with supporting files:

- [Basic](../../lean/Conjectures/YanPengDisjointUnions/Basic.lean) and [Lagrange](../../lean/Conjectures/YanPengDisjointUnions/Lagrange.lean): definitions, the clique bound and optimal weightings
- [Expansion](../../lean/Conjectures/YanPengDisjointUnions/Expansion.lean), [Sums](../../lean/Conjectures/YanPengDisjointUnions/Sums.lean) and [Estimates](../../lean/Conjectures/YanPengDisjointUnions/Estimates.lean): Section 2
- [Rounding](../../lean/Conjectures/YanPengDisjointUnions/Rounding.lean) and [Exchange](../../lean/Conjectures/YanPengDisjointUnions/Exchange.lean): Section 3
- [Large](../../lean/Conjectures/YanPengDisjointUnions/Large.lean), [Comparable](../../lean/Conjectures/YanPengDisjointUnions/Comparable.lean), [Small](../../lean/Conjectures/YanPengDisjointUnions/Small.lean) and [SmallSplit](../../lean/Conjectures/YanPengDisjointUnions/SmallSplit.lean): Sections 4 to 6
- [Splitting](../../lean/Conjectures/YanPengDisjointUnions/Splitting.lean): Theorem 2
- [Avoid](../../lean/Conjectures/YanPengDisjointUnions/Avoid.lean) and [SmallComponent](../../lean/Conjectures/YanPengDisjointUnions/SmallComponent.lean): Section 7
